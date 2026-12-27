# Gegenlese von Eintrag 3 mit Punkt 4 (lange Immunität)

27.12.2026 (Berliner Zeit), Prüfer: Claude Opus 5.6 (KI), dieselbe Sitzung wie `pr-324.md`, `pr-326.md`, `pr-328.md` und `pr-345.md`. An Eintragstexten, Aussagen und Beweisen nicht beteiligt. Die Texte zu Cai, Lei und Wang, zu Breda und Visetti und zu Proposition 3.9 folgen aber Vorschlägen aus `pr-345.md` und dem Neuheitsbericht, den ich dort geprüft habe.
**Geprüfter Stand:** Commit `ffbe872a28063dea4feab804cfec74d26148bf0e` (Zweig `claude/project-thread-75hzv0`, aufgebaut auf Pull Request 350, `472b699`). Gelesen ist nur, was gegenüber `472b699` neu ist, in `lean/ChallengeAgeSIRS.lean`, `lean/SolutionAgeSIRS.lean`, `lean/comparator-age-sirs.json`, `lean/README.md` und `palomar-altersstruktur/`.
Nicht geprüft: die Beweise in `lean/SIRS/AgeStructure/` (dafür `pr-350.md`) und der Lauf auf GitHub.

## 1. Urteil

**Lean-Dateien und Abstract ohne Befund, beide Fassungen von Punkt 4 sind richtig. Eine Zahl in `EXPLAINER.md` war falsch (Befund 1), dazu kamen drei kleine Befunde. In `4b545b6` sind alle vier erledigt (Abschnitt 6).**

| Punkt | Ergebnis |
|---|---|
| Punkt 4, Fassung A und B, englisch und deutsch | **richtig**, keine Voraussetzung fehlt, Abschnitt 2 |
| Übriger Abstract und Titel | **Wort für Wort** wie am freigegebenen Stand `98e6970` (`results/abstract.txt`) |
| `description` in den Metadaten | gleich dem englischen Abstract mit Fassung A |
| Drei neue Sätze, zwei neue Definitionen | gleich in Challenge, Solution und Bibliothek, Abschnitt 3 |
| `EXPLAINER.md`, `KURZFASSUNG.md`, `CHECKLISTE.md`, `lean/README.md` | richtig bis auf die Befunde |
| Metadaten | Zahl zehn, Namen, Grenzen des Inhalts und Angaben zu den Prüfungen stimmen (verglichen mit `pr-350.md`). Neue Einträge haben dieselben Felder wie die alten |
| Befunde F1 und F2 aus `pr-345.md`, Satz zur Neuheit | **umgesetzt**, der Satz zu Proposition 3.9 wörtlich wie geprüft |
| Relative Links | alle Ziele vorhanden, `pr-350.md` auf `main` |

## 2. Punkt 4 im Abstract gegen Lean

| Abstract | Lean | Urteil |
|---|---|---|
| Modell von 2019, dessen Annahmen, trennbare Kontakte (Satz vor Punkt 1) | `Valid`, `Separable` | gleich |
| in fast jedem Alter Infektion im Mittel höchstens 14 Tage, Immunität mindestens ein halbes Jahr, bei festgehaltenen Raten | `RateBounds (365 / 14) 2` | gleich, lebenslange Immunität eingeschlossen |
| höchstens ein Gleichgewicht mit Infektion, bei dem sich Empfängliche in fast jedem Alter mit einer Rate von höchstens 13 pro Jahr anstecken | `low_level_in_numbers` mit `ForceAtMost I 13` | gleich |
| nur B: R0 > 1, und die Rate wäre höchstens das 1,5-Fache der kleinsten Genesungsrate, wenn alle infiziert wären | `exactly_one_if_transmission_is_weak` mit `ForceAtMost P.pop (3 / 2 * γ₀)` | gleich: γ₀ darf jede untere Schranke ab 365/14 sein, die kleinste Rate ist die günstigste Wahl |
| nur B: genau ein Gleichgewicht mit Infektion | Existenz, und jedes stimmt mit ihm überein | gleich |
| Gleichgewichte über der Grenze nicht ausgeschlossen, Einpendeln offen | kein Satz dazu | richtig |

- **A sagt weniger als Lean,** nicht mehr: Es fehlen die allgemeine Formel (`at_most_one_low_level`) und der Zusatz „genau eines“. Beides steht in Lean, `EXPLAINER.md` und den Metadaten. Falsch wird A dadurch nicht. Ich halte wie der Verfasser A für besser, weil die Bedingung in B schwer zu lesen ist.
- **Die übrigen Sätze passen weiter.** Dass die Suchen nicht zeigen, ob „the results above“ bekannt waren, gilt jetzt auch für Punkt 4. Der Hinweis, dass man die Eindeutigkeit nahe bei null aus dem Beweis von Proposition 3.9 ablesen kann, steht nur in `EXPLAINER.md`, Lesefassung und Metadaten. Das genügt mir.

## 3. Lean-Dateien

- `ChallengeAgeSIRS` und `SolutionAgeSIRS` bauen im Container. Challenge hat genau zehn Lücken, eine je Satz.
- `Compare.lean.txt` aus `code/pr-324/`, mit den zehn Namen aus `comparator-age-sirs.json`: 83 Deklarationen verglichen, kein Unterschied (`results/compare.txt`).
- `AxiomAudit.lean` für `SolutionAgeSIRS`: nur `propext`, `Classical.choice`, `Quot.sound`. `leanchecker SolutionAgeSIRS` und `source_check.py` laufen durch.
- `RateBounds` und `ForceAtMost` sind wörtlich die Definitionen aus `ShortStatement.lean`.
- Die Kommentare nennen die Voraussetzungen und was nicht gesagt wird. Richtig.
- `lake comparator` läuft hier nicht (`bwrap` fehlt), das macht GitHub.

## 4. Befunde

1. **Nötig, `EXPLAINER.md`, „Where the theorems stop“.** „The usual level already lies above it from *R₀* about 8.3 on“ bezieht sich auf 13 pro Jahr. Ohne Altersunterschiede und bei langem Leben ist die Ansteckungskraft (R₀ − 1)·γδ/(γ + δ). Mit γ = 365/14 und δ = 2 sind 13 pro Jahr bei R₀ = 8,0 erreicht. 8,3 gehört zur genauen Grenze 13,6.
2. **Klein, „weak“ in `EXPLAINER.md` und Punkt 4 der deutschen Lesefassung.** „One infected person infects at most about 1.5 others“ klingt nach einer Grenze für jeden einzelnen. Lean begrenzt einen Durchschnitt über die Alter der Infizierten. Mit der strengeren Lesart bliebe der Satz richtig, er beschriebe nur nicht die Bedingung in Lean. Vorschlag: „on average“, „im Durchschnitt“.
3. **Klein, `CHECKLISTE.md`.** Der Abgleich der Definitionen ist für sieben Aussagen abgehakt. Er gilt jetzt für alle zehn (Abschnitt 3).
4. **Klein, `EXPLAINER.md` („Who did what“) und `review` in den Metadaten.** Dort steht noch, dass die drei neuen Sätze im Eintrag nicht gegengelesen sind. Mit diesem Bericht nachtragen.

## 5. Wiederholen

```sh
python3 pruefungen/code/eintrag-alter-punkt-4/abstract.py ffbe872a28063dea4feab804cfec74d26148bf0e
cd lean && lake build ChallengeAgeSIRS SolutionAgeSIRS
cp ../pruefungen/code/pr-324/Compare.lean.txt /tmp/Compare.lean
lake env lean --run /tmp/Compare.lean ChallengeAgeSIRS SolutionAgeSIRS \
  $(python3 -I scripts/source_check.py --targets . comparator-age-sirs.json)
```

Prüfer und Verfasser sind dasselbe KI-Modell. Kein Mathematiker hat das gelesen.

## 6. Nachlese von `4b545b6`

Geprüfter Stand: `4b545b616ed21d702a8f2ce3b79d95ed939a1026`. Gegenüber `ffbe872` sind nur vier Textdateien in `palomar-altersstruktur/` geändert, kein Lean.

**Alle vier Befunde sind erledigt.** „About 8“ stimmt, „on average“ und „im Durchschnitt“ stehen da, Checkliste und `review` beschreiben diese Gegenlese richtig. Der Abstract ist unverändert, in den Metadaten steht Fassung A wortgleich. Der neue Kopf der Lesefassung stimmt: Punkt 4 hat im Eintrag bisher nur diese Sitzung gelesen, kein Modell einer anderen Familie.

## 7. Berichtigung, 27.12.2026

**Befund 2 war unvollständig, und das Urteil in Abschnitt 6 dazu zu gut.** Die Umschreibung von „schwach“ über eine gedachte Bevölkerung verlangt auch mit „im Durchschnitt“ weniger als Lean: Ihr fehlt, dass in den ersten Lebenswochen noch kaum jemand infiziert sein kann. Der Zusatz „im Durchschnitt“ stammte von mir und hat das nicht behoben. Dass die Aussage mit der strengeren Lesart (Grenze für jeden einzelnen) richtig bliebe, hatte ich behauptet, aber nicht nachgerechnet. Gefunden hat das die fremde Gegenlese (`gegenlesen-antigravity-eintrag-alter-punkt-4.md`), berichtigt ist es in Pull Request 369 (`pr-369.md`). Lean, Abstract und Fassung B sind nicht betroffen, dort steht die Bedingung aus Lean.
