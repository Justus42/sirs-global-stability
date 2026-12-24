# Prüfung: Netzsatz mit Todesfällen, schnelle Genesung im ersten Stadium (Bedingung (D))

Stand 24.12.2026. Prüfer: Claude Opus 5.6 (KI), am Beweis nicht beteiligt. Dasselbe Modell wie der Verfasser, also keine fremde Sicht. Kein Mathematiker.
Geprüft: `SATZ.md` zu Bedingung (D) (Arbeitsordner `todesfaelle-schnelle-genesung/D/`), sha256 `5f7d2ac0…`. Vorgänger [T] in der Fassung `66593c24…`.

## 1. Urteil

**Der Beweis hält. Ich habe keine Lücke und kein Gegenbeispiel gefunden.** Jeden Schritt der Abschnitte 3 bis 7 habe ich selbst hergeleitet und mit eigenen Programmen nachgerechnet.

Der Status bleibt **behauptet**, denn nach Abschnitt 4 des Protokolls gilt ein Beweis erst mit Lean als geprüft.

**Was das Urteil nicht abdeckt:** Netze, in denen auch Städte nach (A) oder (B) vorkommen, hängen zusätzlich an deren Beweisen ([R], [N], [K] und [T], Abschnitt 3 bis 8). Die habe ich nicht geprüft, bis auf den Kern aus [K]. Netze nur aus Städten nach (D) und (C) brauchen sie nicht.

## 2. Befunde

**Schwer: keine. Mittel: keine.**

**Leicht, nur Wortlaut:**

1. **Abschnitt 1 nennt R0 > 1 nicht.** „Ja, ohne Impfung immer“ und „alle Raten“ stimmen nur bei R0 > 1. Abschnitt 2 hat die Voraussetzung. Vorschlag: in die Antwort aufnehmen.
2. **Abschnitt 1, „Vorausgesetzt ist γ > 0 … und δ > 0“** ist enger als der Satz: δ = 0 ist über (C) erlaubt, und die Tabelle nennt es in der letzten Zeile selbst. Dafür fehlt dort α > 0.
3. **Bezeichnungen:** σ ist in Abschnitt 4 und 5 eine Funktion und in Abschnitt 6 eine Zustandsgröße. Kein Fehler, aber für die Übertragung nach Lean hinderlich. Die Kommentare in `identities.py` und `storage.py` zählen die Abschnitte noch nach einer älteren Fassung (4 und 5 statt 5 und 6).

## 3. Was ich Schritt für Schritt nachgeleitet habe

| Schritt | Ergebnis |
|---|---|
| [T], 2a (Infektionsteil), und dass (1) je Stadt fürs Netz genügt | stimmt, auch mit U, das von der Vergangenheit abhängt und negativ werden darf |
| (2), (3), Nullstellen und (4) | stimmt. Mit ν und η zugleich kommt im Nenner genau νη dazu, die Einschränkung „ν = 0 oder η = 0“ ist also nötig für diese Form |
| **Zusammenfallende oder nicht reelle Nullstellen** | können nicht auftreten: Die Vorzeichen von N bei 0, −ρ̂ und −r̂ sind unter (D), γ > 0, δ > 0 und Todesfällen streng. Nahe daran nachgerechnet, siehe 4 |
| Fall I oder II | lückenlos. Bei Gleichheit gilt Fall II mit c₂ = 0, dort fällt ein Paar weg, das andere hat Gewicht 1 |
| Lemma 1 | stimmt |
| Lemma 2 (Kern aus [K]) | Beweis in [K], Abschnitt 5, Schritt 1 bis 7, ganz nachgeleitet. Er benutzt nur β, ζ > 0 und 0 < s ≤ M. Die Übertragung mit ξ statt ζ ist zulässig |
| 5a bis 5c, beide Fälle für β, Bewegung, Speicher | stimmt, exakt |
| ξ > 0 und M > s | stimmt. Die Gewichte sind ≥ 0, und die Konstanten haben festen Abstand von 0, darum bleibt U auch im Grenzwert endlich |
| (8), P, Θ, (i), (ii), (9) | stimmt, exakt. ξ > 0 in Fall I folgt aus Q ≥ 0, das gilt auf vollen beschränkten Verläufen |
| Bereich σ < ε + ϖ | stimmt. ϖ < s_min/(1 + ε) wird wirklich gebraucht, mit zu großem ϖ ist (1) verletzt |
| Abschnitt 7 | stimmt: untere Schranke für V, Grenzverlauf, Gleichheit nur im Gleichgewicht |
| Stabilität und Eindeutigkeit ([E], Aussage L) | nachgeleitet, Vorzeichen für beliebige Sterberaten exakt bestätigt. Damit folgt aus „kommt beliebig nahe“ auch „läuft hinein“ |
| Voraussetzungen | in Abschnitt 2 vollständig |

Nebenbei: Die Formeln in [T], 2b (geschlossene Städte) habe ich mitgelesen und nachgerechnet, sie stimmen. Eine volle Prüfung von [T] ist das nicht.

## 4. Nachgerechnet mit eigenen Programmen

`code/netzsatz-todesfaelle-schnelle-genesung/run_all.sh`, Ausgaben daneben in `results/`. Bis auf `exact.py` ist das Zahlenrechnung, also Hinweis und kein Beleg.

| Programm | Was | Ergebnis | Kontrolle |
|---|---|---|---|
| `exact.py` | 22 Formeln, aus dem Modell neu hergeleitet, dazu das Vorzeichen in Aussage L | alle stimmen | keine |
| `recheck.py` | (1) je Stadt, 9.900 Städte, 33 Millionen Zustände auf echten Verläufen, auch mit dem ungünstigsten J | nie verletzt | siehe `city.py` |
| `city.py` | kleinerer Lauf mit sechs absichtlich falschen Fassungen (ohne P, ohne 𝓗, zu großes ϖ, ohne M, q = 1, ohne Impfglied) | alle sechs verletzt | das ist die Kontrolle |
| `kernel.py`, `kernel_mp.py` | Kern allein, 8 Millionen Punkte, dazu 60.000 mit dem ungünstigsten M und 80 Stellen | nie verletzt | q = 1 und M < s: verletzt |
| `net.py orbit` | V entlang des Verlaufs, der den Zustand ohne Infektion verlässt, 119 Netze mit 1 bis 5 Städten (I, II, C gemischt) | V fällt immer, V ≥ 0 | ohne U: 15 von 30 Netzen verletzt |
| `net.py end` | 240 simulierte Netze, auch mit Städten nach (A) oder (B) und solchen ohne Satz | 238 laufen ins Gleichgewicht, 2 unentschieden (Rechengrenze) | keine |
| `periodic.py` | Suche nach einem Gegenbeispiel, die U nicht kennt: periodischer Druck, Raten mitgesucht, 52.673 Kurven und 60 Optimierungen unter (D) | keins | Empfängliche sterben häufiger: 12 von 12 Optimierungen finden eine Verletzung, das bekannte Beispiel wird getroffen (−0,411) |

**Grenzfälle, je 900 Städte:** l₁ und l₂ fast gleich; l₂ und l₃ fast gleich ((B) fast erfüllt); knapp beiderseits von Fall I und II; Sterberate bis e⁹-fach; μ bis e⁻²⁰; sehr kleines und sehr großes x*/J* (Letzteres ist R0 nahe 1); s bis 10⁻¹³ und e bis 10⁻¹⁷.

**Auffälligkeiten, alle geklärt:**

- Einfache Genauigkeit meldete in `recheck.py` 3.473 Zustände als verletzt, fast alle bei sehr kleinem x*. Mit 60 Stellen ist keiner verletzt. In `city_probe.txt` stehen solche Meldungen noch (Zeilen `coal12`, `mu0`, `few`).
- Verworfen wurden vor dem Test einige Hundert Zustände, bei denen die Rechnung selbst versagt hatte (mehr Menschen, als das Modell zulässt, oder Unterlauf).
- `periodic.py` zeigt kleine negative Werte bis −0,001. Vier davon, darunter die drei größten, habe ich mit 50 Stellen nachgerechnet, alle sind positiv.
- `kernel.py` zeigt nach der Optimierung zwei negative Werte (bis −0,0014, bei ζ um e²⁹). Mit 80 Stellen sind beide positiv (`kernel_mp.py`).
- Bei einem Netz aus einer Stadt mit Sterberate 5.101 im ersten Stadium brachen beide Löser ab. In anderen Koordinaten (`one.py`) läuft es mit zwei Lösern ins Gleichgewicht. Es ist in den 238 enthalten.
- Bei `net.py orbit` fiel ein weiteres Netz wegen eines Rechenfehlers des Lösers aus.

Die Programme des Verfassers laufen und geben genau seine Ausgaben. Die Zahlen in seinem Abschnitt 8 stimmen damit überein.

## 5. Offene Stelle des Satzes

Der ausgenommene Fall (ν > 0, η = 0, (B) verletzt, κ(δ − ρ̂) > αγ) wurde mitgesucht: 8.268 Kurven, 24 Optimierungen, kein Gegenbeispiel. Das ist nur ein schwacher Hinweis.

## 6. Schwache Stellen dieser Prüfung

1. Verfasser und Prüfer sind dasselbe KI-Modell.
2. Zufallstests treffen schmale Bereiche nicht sicher. Das Urteil stützt sich auf die Herleitung, nicht auf die Zahlen.
3. V′ ist nur für Netze aus Städten nach (D) und (C) gerechnet, Netze mit (A) und (B) sind nur simuliert.

## 7. Nachtrag zur berichtigten Fassung

Fassung `398767f7…` mit der geprüften verglichen: Geändert sind nur die in Abschnitt 2 genannten Wortlaute, der Kopf, die Umbenennung der Kernfunktion in ω (überall, wo sie vorkommt) und ein Änderungsvermerk. In den Programmen sind nur Kommentare geändert. Alle drei Befunde sind behoben, das Urteil gilt auch für diese Fassung.
