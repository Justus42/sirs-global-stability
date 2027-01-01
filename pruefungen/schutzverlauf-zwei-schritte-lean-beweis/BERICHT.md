# Prüfung von Pull Request 436: Schutz, der in zwei Schritten nachlässt, eine Bevölkerung, der Beweis in Lean

1.1.2027, Prüfer: Claude Opus 5.6 (KI), eigene Sitzung, an Aussage, Handbeweis und Lean-Beweis nicht beteiligt. Kein Mathematiker hat ihn gelesen.
**Geprüfter Stand:** `bfc29ab87813858cc5ae46d42d71bd48e8812eea`, Ordner `lean/SIRS/PartialProtection/` (Git-Baum `73363a7d`), in `verallgemeinerung/schutzverlauf-zwei-schritte-lean/` die Dateien `AUSSAGE.md` (sha256 `94e7fe4f…`) und `BEWEIS.md` (`737734c3…`).

## 1. Urteil

**Bestanden.** Die Lean-Sätze sagen, was der Klartext sagt, und sind lückenlos bewiesen. Kein Befund, der geändert werden muss. Für den Status „geprüft“ fehlt nur der volle grüne GitHub-Lauf des Kopfes, der nach `main` kommt.

**Das Urteil gilt auch für den neueren Kopf** `fc55457e82e69fcb01222244314ebeb657064b3d`. Er verbindet den geprüften Stand mit Pull Request 435 (Kopf `51958bd`, geprüft in `../pr-435.md`), weil beide eine Zeile in `lean/SIRS.lean` anfügen. Gelesen habe ich den ganzen Unterschied: Beide Lean-Ordner sind Byte für Byte die geprüften (Git-Bäume `73363a7d` und `94dca958`), ebenso die Texte. Von beiden Ständen weichen nur `lean/SIRS.lean` und `lean/README.md` ab, dort stehen die Zeilen beider Seiten. Die ganze Bibliothek baut (19369 Schritte). Wer diesen Kopf nach `main` bringt, bringt 435 mit.

## 2. Aussage gegen Klartext

`Statement.lean` (sha256 `3a77f47d…`) unterscheidet sich von der vor dem Beweis gelesenen Fassung (Commit `46663d1`) nur in Kommentaren. Ich habe sie trotzdem neu gelesen.

`settling` habe ich mit ausgeschriebenen Definitionen noch einmal formuliert. Diese Fassung folgt in Lean direkt aus dem Satz (`code/Own.lean.txt`, Nr. 1). Versteckt ist also nichts. Die Voraussetzungen sind vollständig:

- Raten c > 0 und d > 0, Empfänglichkeit während des teilweisen Schutzes 0 < σ < 1 (beide Grenzen ausgeschlossen).
- „Beliebiger, beschränkter Verlauf, ansteckend nur in der ersten Phase“ heißt: lam ist messbar, nicht negativ und höchstens C·e^(−ca), also ein festes Vielfaches der Wahrscheinlichkeit, noch voll geschützt zu sein.
- R0 = ∫ lam > 1.
- Am Start sind die Anteile nicht negativ und zusammen höchstens 1. Die Ansteckungskraft F₀ der früher Infizierten ist messbar, nicht negativ, beschränkt, **integrierbar**, geht gegen 0 und ist nicht fast überall 0.
- Verläufe sind Lösungen der Integralgleichungen mit stetigen Anteilen und messbarem, auf endlichen Zeiträumen beschränktem F.

„Integrierbar“ verlangt der Handbeweis `SATZ.md` nicht. Es schränkt das Modell nicht ein: Wer vor der Zeit 0 angesteckt wurde und nur unter vollem Schutz ansteckt, trägt höchstens C·z₀·e^(−ct) bei. `AUSSAGE.md` nennt den Unterschied.

„Jeder Verlauf ins einzige Gleichgewicht“: `settling` gilt für jedes Gleichgewicht mit F > 0, `endemicLevel` sagt, dass es genau eines gibt und dort alle Anteile positiv sind, `exactlyOneCourse`, dass es zu jedem Start genau einen Verlauf gibt. Das Gleichgewicht ohne Infektion gibt es natürlich auch. „Einzig“ heißt: einzig mit Infektion. Konvergiert wird in p, z und F.

**Die Voraussetzungen sind erfüllbar.** In Lean belegt für alle Raten, jedes σ zwischen 0 und 1, jedes R0 > 1 und jede Latenz, samt Verlauf und Grenzwert in einem Satz (Nr. 2).

**Die Voraussetzung „Infektion vorhanden“ ist nötig.** Ohne sie ist der Satz falsch, in Lean widerlegt durch den Verlauf ohne Infektion (Nr. 3).

Nicht enthalten, im Text richtig genannt: σ = 0 und σ ≥ 1, Geburten und Todesfälle, R0 ≤ 1, Geschwindigkeit, lokale Stabilität, Ansteckung anderer während des teilweisen Schutzes, andere Verteilungen der Schutzdauer, mehrere Bevölkerungen.

## 3. Beweis

Alle zwölf Dateien gelesen und mit `BEWEIS.md` verglichen.

- `not_both` (Satz A) deckt alle Lagen der zwei Punkte ab: b₁ < b₂, b₁ > b₂ und denselben Punkt, jeweils für β ≤ 1 und β ≥ 1. Von der Kurve wird nur a₁b₂ ≤ a₂b₁ gebraucht, das folgt aus k = 1/σ > 1. Hier geht σ < 1 ein.
- `exists_choice` (Satz B) gewinnt das stetige β aus Kompaktheit, Zusammenhang des Intervalls und einem Auswahlsatz aus Mathlib. An der Stelle q = 0 ist die Stetigkeit eigens gezeigt.
- `exists_energy` rechnet die Ableitung nach. Die untere Schranke der Energie braucht β ≤ 1/η.
- `city_tendsto` holt die unteren Schranken für die Anteile aus dem Speicherterm, nicht aus der Energie, wie in `BEWEIS.md` 5 (iii) begründet. Dafür muss die Ansteckungskraft so schnell abklingen wie der volle Schutz, mit derselben Rate c. Genau das verlangt `lam_le`.
- `state_tendsto` ist schon für endlich viele Städte mit Gewichten formuliert. Benutzt und hier geprüft ist es für eine Stadt. Ein Satz über das Netz steht in diesem Pull Request nicht.
- `endemicLevel`, `waningAlone`, `exampleTheorem` und `negative_solution` hat die Sitzung geschrieben, die die Aussage gelesen hat. Ich habe diese Beweise daher eigens gelesen. Sie sind richtig.
- Die Zuordnung und die Abweichungen in Abschnitt 8 von `BEWEIS.md` stimmen.

## 4. Läufe

| Probe | Ergebnis |
|---|---|
| `lake build SIRS`, ganze Bibliothek | ohne Fehler, 19351 Schritte (auf vorhandenem Zwischenstand, kein frischer Checkout) |
| Axiom-Audit der zwölf Dateien, samt allem, was sie benutzen | nur `propext`, `Classical.choice`, `Quot.sound` |
| `leanchecker`, jede der zwölf Dateien einzeln | alle angenommen |
| `source_check.py`, Suche nach `sorry`, `native_decide`, `axiom`, `set_option` | nichts |
| Kopfzeile `module` | in jeder Lean-Datei des Repos |
| `check.py` neu ausgeführt | dieselbe `results.txt` |
| 14 verfälschte Fassungen (`code/mutants.sh`) | keine baut, die unverfälschte Kontrolle schon |
| 12 zufällige Fälle simuliert, R0 bis 12, mit Latenz (`code/sim.py`, Gleitkomma, nur ein Hinweis) | alle enden im berechneten Gleichgewicht. Der langsamste (R0 = 1,3) war bei Zeit 250 noch 0,0008 entfernt, in einem längeren Lauf trifft auch er |

Zu den Verfälschungen: Dass der Beweis dann nicht mehr baut, zeigt, dass er die Voraussetzung benutzt, nicht, dass der Satz ohne sie falsch ist. Sicher falsch sind der Hauptsatz ohne Infektion (Abschnitt 2), der mit vertauschten Grenzwerten und beide Fassungen mit F ≠ 0 statt F > 0 (es gibt immer eine Lösung mit F < 0, `negative_solution`).

## 5. Dateien

Geändert sind nur die zwei neuen Ordner und je eine Zeile in `lean/SIRS.lean` und `lean/README.md`. Von den Lean-Dateien, die es im eingereichten Stand `dcd99fe` zur Altersstruktur schon gab, unterscheiden sich nur `lean/SIRS.lean` und `lean/README.md`. Mit `main` (`d27a640`) gibt es keinen Konflikt.

Nach dem Merge passt der Prüfstand nicht mehr („Status behauptet“ in `AUSSAGE.md` und `BEWEIS.md`, dort auch „der Lean-Teil ist noch von keiner anderen Sitzung geprüft“).

## 6. Nicht geprüft

Die Neuheit, `SATZ.md`, das Netz und ob das Modell zu einer bestimmten Krankheit passt.
