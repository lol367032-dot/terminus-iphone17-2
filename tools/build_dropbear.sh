#!/usr/bin/env bash
# Compile dropbear (serveur SSH) pour arm64 iOS sur le runner Codemagic.
# Le binaire est stage dans build/ssh/ puis injecte dans le bundle de l'app
# par l'etape "Package IPA" (il herite ainsi de la signature du bundle).
set -uo pipefail

SDK_PATH=$(xcrun --sdk iphoneos --show-sdk-path)
# v194 : $SRCROOT est vide dans l'etape Codemagic ; on derive la racine du depot
# de l'emplacement du script lui-meme.
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
WORK="$HOME/dropbear-ios"
STAGE="$ROOT/build/ssh"
VERSION=2026.95

mkdir -p "$WORK" "$STAGE"
cd "$WORK" || exit 1

if [ ! -f "dropbear-$VERSION.tar.bz2" ]; then
  curl -fsSL -o "dropbear-$VERSION.tar.bz2" \
    "https://matt.ucc.asn.au/dropbear/releases/dropbear-$VERSION.tar.bz2" || {
      echo "TELECHARGEMENT ECHEC"; exit 1; }
fi

rm -rf "dropbear-$VERSION"
tar xjf "dropbear-$VERSION.tar.bz2" || { echo "EXTRACTION ECHEC"; exit 1; }
cd "dropbear-$VERSION" || exit 1

python3 "$ROOT/tools/dropbear_ios_patch.py" . || { echo "PATCH ECHEC"; exit 1; }

./configure --host=arm64-apple-darwin --disable-zlib \
  CC=clang \
  CFLAGS="-isysroot $SDK_PATH -target arm64-apple-ios13.0 -arch arm64 -O2 -Wno-error -Wno-deprecated-declarations" \
  LDFLAGS="-isysroot $SDK_PATH -target arm64-apple-ios13.0 -arch arm64" || {
    echo "CONFIGURE ECHEC"; exit 1; }

make -j4 PROGRAMS="dropbear dropbearkey" || { echo "MAKE ECHEC"; exit 1; }

cp dropbear "$STAGE/dropbear" || exit 1
cp dropbearkey "$STAGE/dropbearkey" || exit 1
chmod +x "$STAGE/dropbear" "$STAGE/dropbearkey"
ls -l "$STAGE"
file "$STAGE/dropbear" || true
