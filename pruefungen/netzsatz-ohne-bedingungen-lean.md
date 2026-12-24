# Prüfung: Netzsatz ohne Bedingung an die Raten, in Lean

24.12.2026, Prüfer: Claude Opus 5.6 (KI), eigene Sitzung, am Beweis nicht beteiligt.
**Geprüfter Stand:** `f2943a02ac12742f774a12c10cb4199736a4791b`, Kopf von Pull Request 165, ein Commit auf `1a5b763`. Eigene Programme: `code/netzsatz-ohne-bedingungen-lean/`.

## 1. Urteil

| Gegenstand | Urteil |
|---|---|
| **`everyNetworkTheorem`** | **bestanden.** Ohne offene Annahme bewiesen, Lean sagt dasselbe wie der Klartext |
| Voraussetzungen (`Params.Basic`) | alle im Klartext genannt, erfüllbar, keine versteckte gefunden |
| Beispiel `ringEvery` | echt, von keinem älteren Netzsatz des Repos abgedeckt |
| `impfung-netz-alle-raten-lean/BEWEIS.md` | **bestanden**, nirgends stärker als Lean, kleine Befunde |
| Ältere Lean-Dateien | nur Kommentare geändert, dazu eine Importzeile in `SIRS.lean` |
| `check.sh compare` und `check.sh verify` | beide **laufen durch**, alle Negativkontrollen werden abgelehnt |

> Endlich viele Städte, zwei ansteckende Stadien, Impfung, alle Raten je Stadt verschieden. Vorausgesetzt: α > 0, γ + μ > 0, δ + μ > 0, übrige Raten ≥ 0, Netz unzerlegbar, Neugeborene nicht geimpft.
> Bei R0 ≤ 1 läuft jeder Verlauf in den Zustand ohne Infektion, und dieser ist stabil. Bei R0 > 1 ist er nicht stabil. Dann gibt es genau ein Gleichgewicht mit Infizierten, es ist stabil, und jeder Verlauf läuft hinein, bei dem am Anfang noch jemand andere anstecken kann.

**Vor dem Mergen:** „Geprüft“ gilt nach Abschnitt 4 des Protokolls erst, wenn auf GitHub beide Prüfungen für diesen Commit grün sind. Beim Schreiben war „Build“ grün, „Build, axiom audit, controls“ lief noch.

**Was das nicht heißt:** Ob der Satz neu ist, habe ich nicht untersucht. Über die Zeit bis zum Gleichgewicht sagt er nichts, vorher können Wellen kommen. Prüfer und Verfasser sind dasselbe Modell, kein Mathematiker hat das gelesen.

## 2. Befunde, nach Schwere

**Schwer: keine. Mittel: keine.**

### Klein

1. **R0 ist in `BEWEIS.md` nicht erklärt.** Der ganze Satz hängt an dieser Zahl, der Text nennt weder Formel noch Fundstelle (`Params.nextGen`, `Params.R0` in `Statement.lean`). Ebenso fehlt, was „erlaubter Start“ heißt (alle vier Anteile ≥ 0) und dass „unzerlegbar“ die Summe beider Ansteckungsmatrizen meint. Bei einer einzigen Stadt heißt das: Mindestens eine der beiden Ansteckungsraten ist positiv.
2. **Die R0-Formel in arXiv 2202.02993v2 ist eine andere, wenn die Sterberaten der Gruppen verschieden sind.** Gedruckt sind dort die Abgangsraten der angesteckten Gruppe i, richtig sind die der ansteckenden Gruppe j. Das folgt aus der Rechnung F V⁻¹, die im selben Beweis steht. **Das Repo hat die richtige Fassung** (Abschnitt 4). Wer Theorem 14 zitiert, wie `BEWEIS.md` in Abschnitt 2, sollte das in einem Satz dazusagen. Sonst wirkt es, als meinten beide immer dasselbe R0.
3. **„Was schon bekannt war“ ist unvollständig.** Dieselbe Arbeit beweist auch: Aussterben für R0 < 1 bei jeder Dauer der Immunität (Theorem 5), für R0 ≤ 1 ohne Impfung (Theorem 6), Existenz und Eindeutigkeit bei R0 > 1 (Theorem 9) und globale Stabilität für κ = γ mit Immunitätsverlust unter Zusatzbedingungen (Theorem 15). Alles für α, κ, γ, δ gleich in allen Gruppen. `BEWEIS.md` nennt nur Theorem 14 und verweist sonst auf `literatur/`.
4. **Verweise ins Leere, bis andere Pull Requests gemergt sind:** `impfung-netz-kappa-gross/SATZ.md` (172, auch in `RestCity.lean` und `Kernel.lean` genannt), `pruefungen/netzsatz-einfach-lean.md` und `netzsatz-lebenslang-lean.md` (170). Also 170, 171 und 172 vor oder zusammen mit 165 mergen.
5. **Nach dem Mergen veraltet:** Kopf und Abschnitt 7 von `BEWEIS.md` („noch keine andere Sitzung hat verglichen“). Punkt 7.2 ist erledigt: Dass der Netzsatz Vermutung 15 für eine Stadt enthält, ist jetzt in Lean ausgeführt (Abschnitt 3).
6. **`KernelTwo.lean`, Zeile 72:** Der Kommentar nennt als kleinsten Abstand 0,0082. Nachgerechnet sind es 0,00813, also 0,0081. Der Beweis benutzt die Zahl nicht. Und `BEWEIS.md`, Abschnitt 5, sagt für ζ ≥ 1, alles folge aus zwei Schranken für ln. `KernelOne.lean` benutzt zusätzlich ln 3 > 1.

### Hinweise, keine Fehler

- **Gleichgewicht am Rand:** Mit κ = γ = ν = 0 wird niemand immun, und im Gleichgewicht ist z* = 0. Der Satz lässt das zu. „Im Inneren“, wie in den Arbeiten, liegt das Gleichgewicht nur, wenn in jeder Stadt eine der drei Raten positiv ist. Der Klartext behauptet nichts anderes.
- **Eindeutigkeit der Verläufe** ist für Verläufe bewiesen, die für alle t ≥ 0 definiert sind. Über Verläufe, die nur auf einem Stück definiert sind, sagt Lean nichts. Mathematisch ist das Standard.

## 3. Eigene Fassung

`ChallengeN.lean.txt` benutzt nur Mathlib und keine Definition des Repos. `SolutionN.lean.txt` leitet sie aus `everyNetworkTheorem` ab. Bewusst anders geschrieben:

| Stelle | Repo | eigene Fassung |
|---|---|---|
| Zustand | (a, y, z), x als Rest | vier Funktionen S, A, I, R mit vier Gleichungen wie in arXiv 2202.02993, Summe 1 nur am Start verlangt |
| Verlauf | Ableitung für t ≥ 0, bei 0 einseitig | stetig für t ≥ 0, Ableitung nur für t > 0 verlangt |
| Netz | `IsIrreducible` von `WA + WI` | jede Stadt erreicht jede (auch sich selbst) in einem oder mehreren Schritten |
| R0 | Spektralradius der n×n-Matrix | alle Eigenwerte der 2n×2n-Matrix F V⁻¹ aus dem Verfahren von van den Driessche und Watmough |
| Stabilität, Konvergenz | Abstand im Zustandsraum | Beträge für jeden Anteil in jeder Stadt |

| Satz | Inhalt |
|---|---|
| `courses` | zu jedem Start genau ein Verlauf, Anteile bleiben ≥ 0 mit Summe 1 |
| `dies_out` | alle Eigenwerte vom Betrag ≤ 1: kein Gleichgewicht mit Infizierten, Zustand ohne Infektion stabil, zieht alles an |
| `settles` | ein Eigenwert vom Betrag > 1: genau ein Gleichgewicht mit Infizierten, dort S, A, I > 0 in jeder Stadt, stabil, zieht jeden Verlauf mit ansteckendem Start an. Der Zustand ohne Infektion ist nicht stabil |
| `conjecture15` | **Vermutung 15 aus arXiv 2109.05122** mit dem dort gedruckten R0, für α > 0, γ + μ > 0 und alle übrigen Raten ≥ 0 |

In `conjecture15` steht δ + μ > 0 nicht als Voraussetzung, denn es folgt aus R0 > 1.

**`lake comparator` baut beides neu in einer Sandbox und vergleicht:** con-ron, nanoda und der Kernel von Lean nehmen alle vier Sätze an (`results/comparator.txt`).

## 4. Vergleich mit den beiden Arbeiten (Quelltexte gelesen)

Bezeichnungen: δ_A = κ, δ_I = γ, γ (dort) = δ, S, A, I, R = x, a, y, z.

| Punkt | 2109.05122, eine Stadt | 2202.02993v2, n Gruppen | Lean |
|---|---|---|---|
| Gleichungen | (1) | (1) | dieselben |
| Raten | nicht je Stadt (eine Stadt) | nur Ansteckung, μ, ν je Gruppe, α, κ, γ, δ gemeinsam | **alle** je Stadt |
| Vorzeichen der Raten | nicht genannt | nicht genannt | α, γ + μ, δ + μ > 0, sonst ≥ 0 |
| Netz | entfällt | β^A **und** β^I unzerlegbar, Diagonalen ≠ 0 | nur die Summe unzerlegbar, **schwächer verlangt** |
| R0 | Lemma 2 | siehe Befund 2 | F V⁻¹; für eine Stadt genau die gedruckte Formel (`one_eigen`) |
| Starts bei R0 > 1 | Inneres | Inneres | auch am Rand, sobald jemand anstecken kann, **mehr** |
| Stabilität | global asymptotisch stabil im Inneren | ebenso | stabil gegenüber allen erlaubten Starts, dazu Konvergenz |
| R0 = 1 | nur ohne Impfung | nur ohne Impfung | auch mit Impfung |

**Zu Befund 2**, zwei Gruppen mit μ = (0,01; 1), nachgerechnet (`r0_paper.py`):

| Beispiel | F V⁻¹ | Repo | gedruckte Formel | Infektion am Anfang |
|---|---|---|---|---|
| δ = 0,1, ν = 0,1 | 1,75 | 1,75 | 0,42 | wächst |
| dasselbe, μ vertauscht | 0,42 | 0,42 | 1,75 | schrumpft |
| δ = 0 (Lage von Theorem 14) | 2,41 | 2,41 | 0,58 | wächst |

Die gedruckte Formel sagt hier also das Falsche voraus. Bei gleichem μ in allen Gruppen stimmen alle drei Werte überein. Das ist meine Rechnung, bestätigt hat das niemand. Es ist wohl ein Versehen beim Index und betrifft das Repo nicht.

## 5. Randfälle und Voraussetzungen (`Edge.lean.txt`, alles in Lean)

| Fall | Ergebnis |
|---|---|
| **R0 = 1 genau**, mit Impfung und Geburten | Beispiel mit exakt R0 = 1, die Infektion stirbt aus |
| δ = 0, μ = 0, ν = 0, je einzeln | Voraussetzungen erfüllt, R0 > 1, Satz greift |
| nur das erste oder nur das zweite Stadium steckt an | ebenso |
| κ = γ = δ = ν = 0, nur Geburten und Sterbefälle | ebenso, Gleichgewicht mit z* = 0 |
| eine Stadt der neuen Art allein | ebenso |
| δ = μ = 0 | ausgeschlossen, wie der Klartext sagt |
| Netz ohne Städte | R0 = 0, der Satz sagt nichts Falsches |

**Start nur im zweiten Stadium, das niemanden ansteckt:** gehört nicht zu den ansteckenden Starts. Ein solcher Verlauf läuft auch bei R0 > 1 in den Zustand ohne Infektion, das steht so in `ThresholdLaw`. „Bei dem am Anfang noch jemand andere anstecken kann“ gibt das richtig wieder.

**Ältere Sätze:** `lifelongThresholdTheorem`, `coveredLifelongTheorem`, `simpleThresholdTheorem`, `coveredThresholdTheorem`, `thresholdTheorem`, `ratesTheorem`, `networkTheorem` und `unconditionalTheorem` folgen alle aus `everyNetworkTheorem`, in Lean ausgeführt. Der Klartext beansprucht davon nur die ersten fünf.

**Beispiel `ringEvery`:** Alle elf Voraussetzungen und R0 > 1 sind einzeln bewiesen. Stadt 1 hat κ > γ und erfüllt `CondA` nicht. (d), (e) und (e') verlangen κ ≤ γ, scheiden also auch aus. Damit greift kein älterer Netzsatz. Der Satz für eine Stadt greift nicht, weil es drei sind.

**„Wie viel der neue Fall ausmacht“:** Dass für neue Städte δ > 0, ν < κ und δ + ν > γ gilt, habe ich in Lean nachgewiesen.

## 6. Bau, Axiome, Umgehungen

| Frage | Ergebnis |
|---|---|
| Neubau aus frischem Klon, Mathlib aus dem Cache (`check.sh build`) | erfolgreich, 18.971 Schritte. Eine Warnung im Gegenbeispiel (`Variation.lean`), `sorry` nur in den Dateien, in die es gehört (Kontrollen, `Challenge`) |
| Axiome von `everyNetworkTheorem` und meinen vier Sätzen | nur `propext`, `Classical.choice`, `Quot.sound` |
| `check.sh compare` | bestanden für beide Palomar-Einträge, je drei Kernel, alle fünf falschen Paare abgelehnt |
| `check.sh verify` | „ALL CHECKS PASSED“: 239 Module vom Kernel nachgeprüft, darunter alle acht neuen, 76 Negativkontrollen abgelehnt (`results/check_sh.txt`) |
| Kopfzeile `module` | in allen 265 .lean-Dateien des Repos |
| `sorry`, `native_decide`, eigene Axiome, `set_option`, Makros, Notationen, `instance`, `attribute`, `unsafe`, `opaque`, `extern` in den acht neuen Dateien | keine |
| Ältere .lean-Dateien gegenüber `1a5b763` | `CoveredStatement`, `PermanentStatement`, `EarlyCert`, `EarlyRates` ohne Kommentare Zeichen für Zeichen gleich, `SIRS.lean` eine Importzeile mehr |
| `scripts/`, `controls/`, `.github/` | gleich wie auf `main` |

`compare` vergleicht nur die Palomar-Dateien. Der Netzsatz steht dort nicht, für ihn zählt der eigene Vergleich aus Abschnitt 3.

## 7. Klartext gegen Lean

Abschnitte 1 und 3 bis 6 von `BEWEIS.md` mit dem Code verglichen: Modell, Voraussetzungen, Folgerung, Fallunterscheidung, `Units.Rest`, Zerlegung der Ungleichung, die Rolle von β = 0, 1, ∞ und des Randes M = s stimmen. Den Handbeweis [K] habe ich nicht gelesen, Aussagen über Unterschiede zu ihm (Abschnitt 6 dort) also nicht geprüft.
`lean/README.md` nennt den Satz mit allen Voraussetzungen und ist nicht zu stark.

## 8. Was ich nicht geprüft habe

- Neuheit und fremde Arbeiten außer den beiden genannten.
- Den Beweis Zeile für Zeile. Dass die Schlüsse stimmen, bestätigt der Kernel. Gelesen habe ich Aussage, Definitionen, Zusammenbau und die neuen Ungleichungen im Überblick.

**Nachmachen:** In einem frischen Klon des geprüften Stands `ChallengeN.lean`, `SolutionN.lean` und `Edge.lean` nach `lean/` legen, als `lean_lib` in `lakefile.toml` eintragen, in `comparatorN.json` die Pfade einsetzen, dann `lake exe cache get`, `lake comparator --config comparatorN.json`, `lake build Edge`.

## 9. Nachtrag, 24.12.2026: Text-Änderungen in Pull Request 177

Geprüft am Commit `c4583ff5244369d92a574504145f8d91b6d68048` gegen `main` (`9a80e2c`). Nur gelesen und verglichen, nichts neu gebaut und nichts neu gesucht. Prüfer: Claude Opus 5.6 (KI), dieselbe Sitzung wie oben.

**Urteil: bestanden. Inhaltlich ist vor dem Merge nichts zwingend zu ändern.** Die Prüfungen auf GitHub liefen beim Lesen noch und müssen vorher grün sein.

| Teil | Verglichen mit | Ergebnis |
|---|---|---|
| Umfang | Unterschied zu `main` | drei Dateien. In Lean nur ein Kommentar (0,0081 statt 0,0082), er stimmt |
| `impfung-netz-alle-raten-lean/BEWEIS.md`, Abschnitt 1 | `Params.nextGen`, `Params.R0`, `Params.Basic` | Matrix K, X_i, „unzerlegbar“ für die Summe, Fall einer Stadt und erlaubter Start stimmen |
| Abschnitt 2, Theoreme 5, 6, 9, 14, 15 | Quelltext von arXiv 2202.02993v2 | Nummern und Aussagen stimmen, auch die Übersetzung der Bedingungen von Theorem 15 |
| Abschnitt 2, R0-Formel | wie oben, Abschnitt 4 | stimmt und ist vorsichtig genug |
| Abschnitt 2, fremde Beweise für eine Stadt | Literaturbericht, Abschnitt 8.3 | Konten, Daten, Commits und Pull Requests stimmen überein. Die fremden Repos habe ich nicht selbst geöffnet |
| Abschnitte 5 und 7 | Befunde aus Abschnitt 2 oben | eingearbeitet |

**Freiwillig, kann auch später kommen:**

1. Abschnitt 2: Der Artikel setzt voraus, dass beide Ansteckungsmatrizen **einzeln** unzerlegbar sind und keine Null auf der Diagonale haben. Hier reicht die Summe. Das fehlt in der Liste „Darüber hinaus gehen hier“.
2. Abschnitt 2: Laut Literaturbericht bauen 0thomas und bigdog69-lab nach eigener Angabe auf Pull Request 769 auf, und Commit-Daten setzen die Autoren selbst. Die drei Beweise sind also nicht unabhängig voneinander. Beides steht nicht im Text.
3. `impfung-netz-lebenslang-lean/BEWEIS.md`, Abschnitt 2, endet noch mit „Ob das anderswo steht, wurde nicht gesucht“. Das ist seit Abschnitt 8 des Literaturberichts überholt.
