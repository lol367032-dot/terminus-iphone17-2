#!/usr/bin/env python3
"""Patch dropbear pour iOS : pas de /etc/passwd exploitable.

iOS ne fournit pas une base passwd exploitable (et l'app tourne dans un
conteneur).  On synthetise un compte root : l'uid de la session SSH sera 0,
le repertoire courant celui indique par DROPBEAR_HOME, et le shell /bin/sh.
Le mot de passe est verrouille ("!") : seule l'authentification par cle
publique est possible.

Usage: python3 dropbear_ios_patch.py <racine dropbear>
"""
import io
import sys
import os

root = sys.argv[1]

PATCH_COMMON = '''	pw = getpwnam(username);
	if (!pw) {
		return;
	}
'''

REPL_COMMON = '''	pw = getpwnam(username);
	if (!pw) {
		/* iOS patch: no usable /etc/passwd, synthesise a root account. */
		static struct passwd synth_pw;
		const char *home = getenv("DROPBEAR_HOME");
		if (!home) home = "/var/mobile";
		synth_pw.pw_name = (char *)username;
		synth_pw.pw_passwd = (char *)"!";
		synth_pw.pw_uid = 0;
		synth_pw.pw_gid = 0;
		synth_pw.pw_gecos = (char *)"";
		synth_pw.pw_dir = (char *)home;
		synth_pw.pw_shell = (char *)"/bin/sh";
		pw = &synth_pw;
	}
'''

PATCH_PTY = '''	pw = getpwnam(ses.authstate.pw_name);
	if (!pw)
		dropbear_exit("getpwnam failed after succeeding previously");
'''

REPL_PTY = '''	pw = getpwnam(ses.authstate.pw_name);
	if (!pw) {
		/* iOS patch: keep the synthetic root account. */
		static struct passwd synth_pw;
		const char *home = getenv("DROPBEAR_HOME");
		if (!home) home = "/var/mobile";
		synth_pw.pw_name = ses.authstate.pw_name;
		synth_pw.pw_passwd = (char *)"!";
		synth_pw.pw_uid = 0;
		synth_pw.pw_gid = 0;
		synth_pw.pw_gecos = (char *)"";
		synth_pw.pw_dir = (char *)home;
		synth_pw.pw_shell = (char *)"/bin/sh";
		pw = &synth_pw;
	}
'''

targets = [
    (os.path.join(root, "src", "common-session.c"), PATCH_COMMON, REPL_COMMON),
    (os.path.join(root, "src", "svr-chansession.c"), PATCH_PTY, REPL_PTY),
]

for path, old, new in targets:
    with io.open(path, "r", encoding="utf-8", newline="") as handle:
        text = handle.read()
    if new.split("\n")[2] in text:
        print("deja patche: %s" % path)
        continue
    if old not in text:
        raise SystemExit("ancre introuvable dans %s" % path)
    text = text.replace(old, new, 1)
    with io.open(path, "w", encoding="utf-8", newline="") as handle:
        handle.write(text)
    print("patche: %s" % path)
