# Eintrag 4: gemeinsamer Aufbau

> **PLAN, umgesetzt.** Stand 27.12.2026, Claude Opus 5.6 (KI). Alle vier Teile sind in Lean bewiesen, geprüft und im Eintrag, der volle GitHub-Lauf steht aus. Teil 4 steht im Abstract und in der Lesefassung bei Punkt 1. Wo dieser Plan und die fertigen Texte sich unterscheiden, gelten die Texte. Seit dem 1.1.2027 enthält der Eintrag außerdem gemischten Schutz mit Krankheitstoten und Schutz in zwei Schritten, als Punkte 2 und 3 im Abstract. Dieser Plan kennt beide noch nicht.

Justus hat am 27.12.2026 entschieden: Die Schwankung der Schutzdauer (Punkt 1 der Rangliste) und die Vorsicht bei hohen Fallzahlen (Punkt 3) kommen in den Eintrag. Kurz und lang Geschützte gemischt, mit Krankheitstoten (Punkt 2), wird getrennt versucht und kommt vorerst nicht hinein.

Grundlagen: `verallgemeinerung/schutzverlauf-verstaerkung/SATZ.md` und `BERICHT.md` (Pull Request 383), `pruefungen/pr-383.md`, `pruefungen/pr-386.md` (Pull Request 387), für die Dauerwelle `pruefungen/pr-393.md`, für die Wellen bei wenig Schwankung `pruefungen/pr-395.md`.

## 1. Die Geschichte in einem Satz

**Ob sich eine Infektion mit nachlassendem Schutz immer einpendelt, entscheidet nicht, wann jemand ansteckend ist, sondern wie unterschiedlich lange der Schutz bei verschiedenen Menschen hält.**

Alle Teile liegen auf derselben Achse. Sie zeigt, wie stark die Schutzdauer von Mensch zu Mensch schwankt (Standardabweichung geteilt durch Mittelwert, gezählt ab der Ansteckung):

| Schwankung | Was gilt | Teil | Stand |
|---|---|---|---|
| 0 %, alle gleich lang | Dauerwellen, sogar bei der einfachsten Ansteckungskurve | 2 | in Lean bewiesen und geprüft |
| unter etwa 48 %, jede Verteilung | es gibt immer einen Ansteckungsverlauf mit Dauerwellen, für R0 knapp über 1 | 3 | in Lean bewiesen und geprüft |
| Gammaverteilung, unter 71 % | es gibt einen Ansteckungsverlauf mit Dauerwellen, für R0 knapp über 1 | 3 | in Lean bewiesen und geprüft |
| Gammaverteilung, ab 71 % | jeder Verlauf pendelt sich ein | 3 | in Lean bewiesen und geprüft |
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
| 2 | `wave_in_numbers`, `waves_exist`, `only_the_distribution_matters`, `past_determines_course`, `ordinary_case` | im Eintrag |
| 3 | (nicht im Eintrag) | Satz 1: Gilt Bedingung (b), schwankt die Schutzdauer um mindestens √(π²/8 − 1) ≈ 48,3 % |
| 3 | `little_variation_gives_waves`, `gamma_waves` | Folgerung 5: unter 48,3 % gibt es einen zulässigen Ansteckungsverlauf mit Dauerwelle |
| 3 | `gamma_settles`, `gamma_exact_limit` | Folgerung 3: bei Gammaverteilung pendelt sich genau dann alles ein, wenn die Form höchstens 2 ist |
| 4 | `caution_always_settles` und vier weitere mit `caution_` | Satz 7, im Eintrag |

- Satz 1 allein sagt Nichtmathematikern nichts. In den Eintrag gehört Folgerung 5, der Satz 1 bleibt in der Bibliothek.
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
- **Vorsicht:** nur ohne Verzögerung und nur, solange der Ansteckungsdruck mit mehr Infizierten nicht sinkt. Außerdem muss die Kurve bei null eine endliche, positive Steigung haben. Glatt sein muss sie in der Lean-Fassung nicht. Für konstante Raten steht das Entsprechende schon in `verallgemeinerung/saettigung`.
- **Gemessene Krankheiten nicht einordnen.** Die gemessenen Kurven sind Mittelwerte und unterscheiden nicht, ob alle halb oder die Hälfte ganz geschützt ist (`BERICHT.md`, „Gemessene Schutzverläufe“).

## 8. Bild

Die Achse aus Abschnitt 1 als Streifen von 0 bis 100 %, mit den Marken 48 % und 71 %. Darüber drei kleine Verläufe mit demselben R0 und derselben mittleren Schutzdauer: Dauerwelle bei fester Dauer, Form 2 und Form 1. Kennzeichnen, was gerechnet ist. Das jetzige Bild (drei Ansteckungsverläufe, ein Niveau) bleibt bei Teil 1.

## 9. Was vor den Texten noch fehlt

- [ ] Lean-Beweise zu Teil 2, 3 und 4, je von einer anderen Sitzung geprüft, die Aussagen vorher gelesen.
- [ ] Pull Requests 383 und 387 auf `main`.
- [x] Literatursuche zu Teil 3 und 4 (Pull Request 389), eingearbeitet in Abschnitt 10.
- [ ] Gegenlese von 389 fertig und auf `main`, Änderungen in Abschnitt 10 nachgezogen.
- [ ] Neuheit wird auch für Teil 3 und 4 nirgends behauptet.
- [ ] Titel und Abstract erst danach an Justus.

## 10. Frühere Arbeiten zu Teil 3 und 4

Grundlage: `literatur/2026-12-27_schwankung-saettigung-neuheit.md` (Pull Request 389, **wird noch gegengelesen**), vor allem Abschnitt 5. „Gelesen“ heißt: die einschlägigen Teile.

| Zu | Arbeit | Was sie schon hat | Gelesen |
|---|---|---|---|
| 3 | **Lin und Hu**, arXiv 1809.07460 | Bedingung (b) als Bedingung an Verteilungen. Gammaverteilungen mit Form bis 2 erfüllen sie | ja |
| 3 | **Gonçalves, Abramson, Gomes 2011**, arXiv 0912.1250 | nächste Arbeit: SIRS, Ansteckungs- und Schutzdauer gammaverteilt, Ansteckungskraft konstant, linearisiert und numerisch. Bei Schutzform 1 keine Wellen, bei jeder Form darüber möglich. Je breiter eine Verteilung, desto enger muss die andere sein | ja |
| 3 | Hethcote, Stech, van den Driessche 1981 | feste Schutzdauer kann periodische Lösungen erzeugen, exponentielle nicht | nein |
| 3 | Diekmann, Montijn 1982 | derselbe Weg zu Wellen (Verzweigung) bei fester Schutzdauer und beliebigem Ansteckungsverlauf | Vorabdruck |
| 3 | Anderson 1993, 10.1007/BF01063737 | Stabilität nach der relativen Varianz einer Verzögerung. Ob die Schranke von 48 % darin steckt, ist offen | nein |
| 3 | Ehm, Gneiting, Richards 2004, 10.1090/S0002-9947-04-03502-0 | verwandtes Extremalproblem | nein |
| 4 | **Enatsu, Nakata, Muroya 2012**, 10.1016/j.nonrwa.2012.01.007 | nächste Arbeit: praktisch dieselbe Klasse von Sättigungen, Schutzverlust, Einpendeln **unter einer Bedingung an die Raten**. Eine Bevölkerung, Geburten und Todesfälle | ja |
| 4 | Dieselben 2012, 10.1016/S0252-9602(12)60066-6 | dasselbe bei kleiner Rate des Schutzverlusts, mit Zusatzbedingung | ja, Autorenfassung |
| 4 | Bentout, Touaoula, arXiv 1708.05726 | Infektionsalter und Sättigung der gesamten Ansteckungskraft, aber bleibender Schutz | ja |
| 4 | Peng, Yang 2020; Muroya, Kuniya, Enatsu 2015; Huo, Yang, Xiang 2019 | **können Teile von Teil 4 enthalten** | nur Abstract oder Referat |

**Folgen für den Text:**
- Bei Teil 3 steht Lin und Hu direkt neben der Grenze bei Form 2, nicht erst in der Literaturliste: Dass (b) bis Form 2 gilt, wird hier nicht zuerst gezeigt.
- Im Abschnitt zu Teil 3 steht vorn, dass eng verteilte Schutzdauern als Ursache von Wellen seit 1981 untersucht werden und Gonçalves, Abramson und Gomes die Grenze für konstante Ansteckungskraft gerechnet haben.
- Zwei verschiedene Grenzen auseinanderhalten: Gonçalves u. a. finden Form 1 für den **Schutz nach der ansteckenden Zeit**. Unsere Form 2 gilt für die **ganze Zeit ab der Ansteckung**. Das widerspricht sich nicht: Bei exponentieller ansteckender Zeit liegt auch hier die Grenze für den Schutz danach bei Form 1 (Folgerung 4).
- Teil 4 unterscheidet sich von Enatsu, Nakata und Muroya im Modell: Dort wirkt die Sättigung unter dem Integral, hier auf die gesamte Ansteckungskraft. Deshalb nicht schreiben, unser Satz enthalte ihren oder hebe ihre Bedingung auf.

**Nicht schreiben:**
- dass die Ungleichung, die Grenze bei Form 2 oder der Satz zur Vorsicht neu seien,
- dass enge Schutzdauern als Ursache von Dauerwellen hier entdeckt würden,
- dass Teil 4 eine offene Frage aus der Literatur beantworte.

**Englischer Baustein** (nach Abschnitt 5 des Berichts, vor Gebrauch gegenlesen lassen):

> Nonnegativity of the sine transform is a known condition in probability theory and is known to hold for gamma distributions with shape at most 2 (Lin and Hu). Sustained oscillations for narrowly distributed immune periods have been studied since Hethcote, Stech and van den Driessche (1981); see also Gonçalves, Abramson and Gomes (2011). For saturated incidence with waning immunity, global stability under conditions on the rates was proved by Enatsu, Nakata and Muroya (2012). Our literature search was limited, and several related papers were available to us only as abstracts.

**Lücken der Suche**, im Eintrag zu nennen: Anderson 1991 bis 1993 ungelesen, die drei Arbeiten zu Teil 4 nur als Abstract oder Referat bekannt, die Suche zur Schwankung der Immunitätsdauer vom Sicherheitsfilter gestoppt, keine vollständige Suche nach zitierenden Arbeiten.
