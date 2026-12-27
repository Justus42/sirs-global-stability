# Eintrag 4: gemeinsamer Aufbau

> **NUR EIN PLAN.** Stand 27.12.2026, Claude Opus 5.6 (KI). Teil 1 ist in Lean bewiesen und geprüft, aber noch nicht auf `main`.
> Zu den Teilen 2 bis 4 **fehlen die Lean-Beweise**. Nichts davon steht als Ergebnis im Eintrag. Fertige Texte erst nach den Beweisprüfungen.

Justus hat am 27.12.2026 entschieden: Die Schwankung der Schutzdauer (Punkt 1 der Rangliste) und die Vorsicht bei hohen Fallzahlen (Punkt 3) kommen in den Eintrag. Kurz und lang Geschützte gemischt, mit Krankheitstoten (Punkt 2), wird getrennt versucht und kommt vorerst nicht hinein.

Grundlagen: `verallgemeinerung/schutzverlauf-verstaerkung/SATZ.md` und `BERICHT.md` (Pull Request 383), `pruefungen/pr-383.md`, `pruefungen/pr-386.md` (Pull Request 387), für die Dauerwelle `ZWEITER_TEIL_ENTWURF.md`.

## 1. Die Geschichte in einem Satz

**Ob sich eine Infektion mit nachlassendem Schutz immer einpendelt, entscheidet nicht, wann jemand ansteckend ist, sondern wie unterschiedlich lange der Schutz bei verschiedenen Menschen hält.**

Alle Teile liegen auf derselben Achse. Sie zeigt, wie stark die Schutzdauer von Mensch zu Mensch schwankt (Standardabweichung geteilt durch Mittelwert, gezählt ab der Ansteckung):

| Schwankung | Was gilt | Teil | Stand |
|---|---|---|---|
| 0 %, alle gleich lang | Dauerwellen, sogar bei der einfachsten Ansteckungskurve | 2 | Aussage gelesen, Lean-Beweis läuft |
| unter etwa 48 %, jede Verteilung | es gibt immer einen Ansteckungsverlauf mit Dauerwellen | 3 | Handbeweis gelesen |
| Gammaverteilung, unter 71 % | es gibt einen Ansteckungsverlauf mit Dauerwellen | 3 | Handbeweis gelesen |
| Gammaverteilung, ab 71 % | jeder Verlauf pendelt sich ein | 3 | Handbeweis gelesen |
| gewöhnliches SIRS, zwei Phasen: 71 % bis unter 100 % | jeder Verlauf pendelt sich ein, auch in Netzen | 1 | in Lean bewiesen und geprüft |

**Das Bindeglied:** Sind die beiden Phasen des gewöhnlichen SIRS-Modells gleich lang (im Mittel), ist die Schutzdauer gammaverteilt mit Form 2, und die Schwankung ist genau 1/√2, also 71 %. Der SIRS-Satz reicht also genau bis an die Grenze, und die Grenze zeigt, dass man ihn innerhalb der Gammaverteilungen nicht weiter ausdehnen kann. Die feste Schutzdauer ist das andere Ende der Achse.

## 2. Reihenfolge im Eintrag

1. **Es pendelt sich ein** (SIRS-Satz). Gewöhnlicher Schutz, beliebiger Ansteckungsverlauf, eine Bevölkerung und Netze. Wie bisher.
2. **Es muss nicht** (Gegenbeispiel). Alle gleich lang geschützt: Dieselbe Welle kommt immer wieder. Tauscht man nur die Art des Schutzes aus, pendelt sich die Infektion ein. Das Beispiel zeigt an einem einfachen Ansteckungsverlauf, worauf es ankommt.
3. **Wo die Grenze liegt.** Erst die 48 % für jede Verteilung, dann die genaue Grenze von 71 % für Gammaverteilungen. Damit ist die Frage aus dem Titel für diese Familie beantwortet.
4. **Vorsicht ändert nichts daran.** Steigt der Ansteckungsdruck bei vielen Infizierten weniger als proportional, weil Menschen vorsichtiger werden, pendelt sich alles weiter ein. Das gilt, solange der Druck insgesamt nicht sinkt.

Teil 4 kommt zuletzt, weil er nicht auf der Achse liegt. Er beantwortet die nächstliegende Rückfrage: „Und wenn sich das Verhalten ändert?“

**Warum 2 vor 3:** Das Gegenbeispiel ist anschaulich und hat einen natürlichen Ansteckungsverlauf. Die Wellen in Teil 3 brauchen künstliche Verläufe, nahe der Grenze auch ein R0 knapp über 1. Ohne Teil 2 sähen Wellen wie eine reine Kunstfigur aus, ohne Teil 3 wie ein Einzelfall.

## 3. Kernaussage für Ärzte

- Ein Mittelwert der Schutzdauer reicht nicht, um regelmäßige Wellen vorherzusagen. Es zählt auch, wie verschieden lange der Schutz hält.
- Klingen Wellen nicht ab, kommen im Modell als Erklärung infrage: sehr einheitlich langer Schutz, oder etwas, das hier fehlt, etwa Jahreszeiten und neue Varianten. Der Zeitpunkt der Ansteckung allein und Vorsicht, die ohne Verzögerung und ohne Überreaktion wirkt, reichen bei gewöhnlichem Schutz nicht.
- **Nicht daraus folgt**, dass eine Krankheit mit wenig schwankendem Schutz Wellen hat, oder dass eine gemessene Krankheit auf einer bestimmten Seite der Grenze liegt.

## 4. Titel und Abstract, Skizze (nicht zur Freigabe)

Titel, eine Möglichkeit: *When does an infection with waning immunity settle? The role of variation in the time of protection*

Gerüst des Abstracts, jeder Punkt ein bis drei Sätze:

> Question. Answer in one sentence: it depends on how much the time of protection varies between people.
> 1. Ordinary SIRS protection: it always settles, for one population and for networks, whatever the timing of infectiousness.
> 2. Protection of exactly the same length: an example with a wave that repeats itself forever.
> 3. The limit: below about 48% variation there is always some course of infectivity with permanent waves; for gamma distributions the exact limit is 71%.
> 4. Caution at high case numbers does not change 1.
> What this means and what does not follow. Known before. Three papers known only from abstracts. AI paragraph.

Der bisherige Abstract hat gut 3000 Zeichen, erlaubt sind weniger als 10 000. Ziel: höchstens 4000, sonst liest ihn niemand. Der Absatz zu früheren Arbeiten muss dafür kürzer werden, Einzelheiten in die Metadaten. Der Hinweis auf Huo, Yang und Xiang bleibt.

## 5. Sätze für `ChallengeWaningSIRS.lean`

Vorläufige Namen. Die sechs vorhandenen Sätze bleiben unverändert.

| Teil | Satz | Inhalt |
|---|---|---|
| 1 | die sechs vorhandenen | |
| 2 | `wave_in_numbers`, `waves_exist`, `only_the_distribution_matters`, `past_determines_course`, `ordinary_case` | siehe `ZWEITER_TEIL_ENTWURF.md` |
| 3 | `variation_at_least` | Satz 1: Gilt Bedingung (b), schwankt die Schutzdauer um mindestens √(π²/8 − 1) ≈ 48,3 % |
| 3 | `waves_if_variation_is_small` | Folgerung 5: unter 48,3 % gibt es einen zulässigen Ansteckungsverlauf mit Dauerwelle |
| 3 | `gamma_settles_iff` | Folgerung 3: bei Gammaverteilung pendelt sich genau dann alles ein, wenn die Form höchstens 2 ist |
| 4 | `caution_settles` | Satz 7 |

- `variation_at_least` allein sagt Nichtmathematikern nichts. In den Eintrag gehört vor allem Folgerung 5, der Satz 1 kann in der Bibliothek bleiben.
- **Ein gemeinsames Modell.** Teil 1 rechnet mit den Anteilen y und z, Teil 2 mit einem Schutzverlauf Q und einer Vergangenheit. Teile 3 und 4 sollten das Modell aus Teil 2 benutzen (`IsCourse Q lam J₀ S F`), sonst braucht der Eintrag drei Modelle und Brücken dazwischen. `ordinary_case` verbindet dann alles mit Teil 1. Bitte an die Lean-Verfasser.
- **Umfang:** Die Challenge-Datei darf 1000 Zeilen haben, jetzt sind es 290. Das sollte reichen. Die Bauzeit auf GitHub ist die engere Grenze.

## 6. Wenn ein Beweis ausfällt

| Fehlt | Dann |
|---|---|
| Einpendeln für Gammaformen unter 2 (Form 1 bis 2 und unter 1) | Grenze nur einseitig: Wellen unter 71 %, Einpendeln für den Schutz des SIRS-Satzes, darin Form 2. „Genaue Grenze“ streichen |
| Wellen in Teil 3 | Teil 3 ganz weglassen. Satz 1 allein sagt nur etwas über eine Bedingung, nicht über Wellen. Teil 1, 2 und 4 tragen den Eintrag auch so |
| Teil 4 | weglassen, die Geschichte bleibt ganz |
| Teil 2 | Teil 3 übernimmt die Rolle des Gegenbeispiels, die Anschaulichkeit fehlt |

## 7. Wortlaut, der leicht falsch wird

- **„Unter 48 % gibt es Wellen“ ist falsch.** Richtig: Es gibt dann **einen denkbaren Ansteckungsverlauf** mit Dauerwellen, für bestimmte R0. Bei einem anderen Verlauf kann sich alles einpendeln.
- **„Ab 71 % pendelt sich alles ein“ gilt nur für Gammaverteilungen** (und für den Schutz des SIRS-Satzes). Für beliebige Verteilungen entscheidet die Schwankung allein nicht. Die 48 % sind dort nur eine Grenze nach unten: Bei Form 3 mit 58 % gibt es noch Wellen.
- **71 % ist die Garantie für jeden Ansteckungsverlauf.** Bei gleichbleibender Ansteckungskraft, kurzer Infektion und R0 von 2 bis 5 dämpfen nach der Rechnung schon 10 bis 30 % kleine Störungen. Das ist nicht bewiesen.
- **Was schwankt:** die Zeit von der Ansteckung bis zur vollen Empfänglichkeit, die ansteckende Zeit eingeschlossen, und nicht die Zeit bis zur Wiederansteckung, die man misst.
- **Schwankung heißt Unterschied zwischen Menschen,** nicht allmähliches Nachlassen beim Einzelnen. Das ist im Modell nicht enthalten.
- **Wellen in Teil 3** hängen in ihrem Ansteckungsverlauf von der Größe der Welle ab, sind klein, und ihre Stabilität ist nicht bewiesen.
- **Vorsicht:** nur ohne Verzögerung und nur, solange der Ansteckungsdruck mit mehr Infizierten nicht sinkt. Außerdem muss die Kurve bei null eine endliche, positive Steigung haben und überall glatt genug sein. Für konstante Raten steht das Entsprechende schon in `verallgemeinerung/saettigung`.
- **Gemessene Krankheiten nicht einordnen.** Die gemessenen Kurven sind Mittelwerte und unterscheiden nicht, ob alle halb oder die Hälfte ganz geschützt ist (`BERICHT.md`, „Gemessene Schutzverläufe“).

## 8. Bild

Die Achse aus Abschnitt 1 als Streifen von 0 bis 100 %, mit den Marken 48 % und 71 %. Darüber drei kleine Verläufe mit demselben R0 und derselben mittleren Schutzdauer: Dauerwelle bei fester Dauer, Form 2 und Form 1. Kennzeichnen, was gerechnet ist. Das jetzige Bild (drei Ansteckungsverläufe, ein Niveau) bleibt bei Teil 1.

## 9. Was vor den Texten noch fehlt

- [ ] Lean-Beweise zu Teil 2, 3 und 4, je von einer anderen Sitzung geprüft, die Aussagen vorher gelesen.
- [ ] Pull Requests 383 und 387 auf `main`.
- [ ] **Literatur zu Teil 3 und 4 als eigener Auftrag.** Bisher nur in der Erkundung genannt: Gonçalves, Abramson und Gomes 2011 (Gammaverteilung, kleine Störungen, gerechnet) und Nevermann und Gros 2024 (numerisch). Eine Suche zur Schwankung der Schutzdauer hat der Sicherheitsfilter gestoppt, sie wird nicht umformuliert und bleibt als Lücke genannt. Zur Sättigung mit beliebigem Ansteckungsverlauf ist bisher nicht eigens gesucht worden, mehrere der genannten Arbeiten haben allgemeinere Ansteckungsgesetze als hier.
- [ ] Neuheit wird auch für Teil 3 und 4 nirgends behauptet.
- [ ] Titel und Abstract erst danach an Justus.
