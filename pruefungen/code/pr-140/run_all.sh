#!/bin/sh
# Aufruf: sh run_all.sh <Pfad zu wave_start.npy aus Pull Request 140>   (rund eine Minute; braucht numpy, scipy, python-flint)
# eigene_fassung.lean.txt: als .lean-Datei speichern und im Ordner lean/ mit `lake env lean <Datei>` pruefen.
set -e
start=$(realpath "$1"); cd "$(dirname "$0")"; mkdir -p results; tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
python3 zertifikat.py "$start" "$tmp/welle.npz" > results/zertifikat.txt
python3 kontrolle.py "$tmp/welle.npz" > results/kontrolle.txt
python3 netz.py "$tmp/welle.npz" > results/netz.txt
