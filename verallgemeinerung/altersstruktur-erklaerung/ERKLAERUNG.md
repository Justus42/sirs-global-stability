# Gleiche Krankheit, gleiche Bevölkerung, zwei verschiedene Ausgänge

26.12.2026, Claude Opus 5.6 (KI). **Entwurf für Justus**, Bild und Erklärung zum Eintrag Altersstruktur. Nichts eingereicht. Kein Mathematiker hat die Beweise gelesen.

![Links: Zwei Bevölkerungen mit gleichen Raten. Die eine startet mit 1 von 100 Infizierten und läuft auf 4 von 100 zu, die andere startet mit 20 von 100 und läuft auf 74 von 100 zu. Rechts: Infizierte nach Alter auf beiden Niveaus.](zwei-bevoelkerungen.png)

*Zwei Bevölkerungen mit denselben künstlichen Raten. Am Anfang ist niemand immun, und in jedem Alter ist derselbe Anteil infiziert: 1 oder 20 von 100. Umgeschlagen ist es in der Rechnung schon bei knapp 3 von 100, diese Zahl gilt nur für das Beispiel. Links: der Verlauf. Rechts: wer auf den beiden Niveaus infiziert ist. Alle Kurven sind gerechnet, nicht bewiesen. Was Lean dazu beweist, steht unten.*

## Die Frage

Manche Infektionen kann man immer wieder bekommen, weil der Schutz nach einer Weile nachlässt. Breitet sich so eine Infektion aus, erwartet man, dass sie sich irgendwann auf ein festes Niveau einpendelt. Aber ist es immer **dasselbe** Niveau, egal wie es angefangen hat?

Schwierig wird das, wenn das Alter zählt: wie leicht man sich ansteckt, wie schnell man gesund wird, wie lange der Schutz hält und wie stark man andere ansteckt. Okuwa, Inaba und Kuniya ließen 2019 für ein solches Modell offen, ob es nur ein Niveau gibt.

## Die Antwort

**Ja, wenn der Schutz kurz ist.** Kann sich die Infektion ausbreiten (R0 über 1) und hält der Schutz in jedem Alter im Mittel höchstens doppelt so lange wie die Infektion, gibt es im Modell genau ein Niveau, und jeder Verlauf mit Infizierten läuft dorthin. Das ist in Lean bewiesen.

**Sonst nicht immer.** Das Bild zeigt ein Beispiel, in dem die Vorgeschichte entscheidet: Eine Bevölkerung landet bei 4 von 100 Infizierten, die andere bei 74 von 100. Beide Niveaus sind stabil, nach einer kleinen Störung kehrt die Infektion also zum selben Niveau zurück. Dass es in diesem Beispiel zwei stabile Niveaus gibt, ist in Lean bewiesen. Die Zahlen 4 und 74 und der Weg dorthin sind gerechnet.

**Wie genau ist die Grenze 2?** Es kommt darauf an, wie oft die mittlere Dauer des Schutzes in ein Leben passt. Die 2 ist scharf, wenn das beliebig oft sein darf: Zu jedem Faktor über 2 gibt es dann ein Beispiel mit mindestens drei Niveaus. Das ist in Lean bewiesen. Es gilt auch bei fester Lebensspanne, solange der Schutz beliebig kurz sein darf. Das folgt durch Umrechnen der Zeit, von Hand, nicht in Lean. Liegen Lebensspanne und Schutzdauer beide fest, kann die Grenze höher liegen, das ist offen. Umfasst ein Leben nur wenige Schutzdauern, liegt sie laut Rechnung höher. Über der Grenze **kann** es mehrere Niveaus geben, es muss nicht. Und ob sie stabil sind, sagt dieser Satz nicht.

## Warum die Vorgeschichte zählt

Im Beispiel stecken nur zwei Altersgruppen andere an: Menschen ab 44 stark, 22-Jährige schwach. Alle übrigen Infizierten, auch Kinder, stecken hier niemanden an. Auch das ist künstlich. Entscheidend ist, wie viele ab 44 infiziert sind, und das hängt davon ab, was viel früher im Leben geschah:

- **Wer als Kind und Jugendlicher (bis 20) verschont bleibt**, steckt sich mit 21 fast sicher an, denn in diesem Jahr ist man extrem empfänglich. Mit 23 wird er gesund, bleibt für den Rest des Lebens geschützt und steckt ab 44 niemanden an.
- **Wer sich bis 20 ansteckt**, wird mit 20 gesund und ist mit 21 gerade geschützt. Mit 22 verliert er den Schutz und kann sich als Erwachsener erneut anstecken. Diese zweite Infektion bleibt, und er steckt ab 44 andere an.

Gibt es wenige Infizierte, trifft es kaum Kinder. Dann gibt es später kaum ansteckende Ältere, und es bleibt bei wenigen. Gibt es viele, stecken sich fast alle Kinder an, später sind fast alle Älteren ansteckend, und es bleibt bei vielen. Jedes Niveau erhält sich selbst. Ganz verschwindet die Infektion auch unten nicht, denn R0 liegt weit über 1: Wird sie sehr selten, nimmt sie wieder zu.

## Was bewiesen ist und was nur gerechnet

| Aussage | Stand |
|---|---|
| Genau ein Niveau, wenn R0 über 1 liegt und der Schutz höchstens doppelt so lange hält wie die Infektion | in Lean bewiesen |
| Unter denselben Bedingungen läuft jeder Verlauf mit Infizierten dorthin | in Lean bewiesen |
| Im Beispiel des Bildes: zwei stabile Niveaus, dazwischen ein drittes | in Lean bewiesen |
| Wer nahe genug an einem der beiden Niveaus ist, läuft dorthin | in Lean bewiesen |
| Liegt der Ansteckungsdruck 70 Jahre lang in einem festen Bereich um eines der beiden Niveaus, läuft alles dorthin | in Lean bewiesen |
| Die 2 ist scharf, wenn beliebig viele Schutzdauern in ein Leben passen dürfen | in Lean bewiesen |
| Das gilt auch bei fester Lebensspanne, wenn der Schutz beliebig kurz sein darf | von Hand aus dem Lean-Satz gefolgert |
| Die Grenze liegt höher, wenn ein Leben nur wenige Schutzdauern umfasst | offen, nur gerechnet |
| Verlauf der Kurven im Bild, die Zahlen 4 und 74 von 100 | nur gerechnet |
| Von 1 von 100 geht es nach unten, von 20 von 100 nach oben, Umschlag bei knapp 3 von 100 | nur gerechnet |

**Die Kreise im Bild:** Dort liegt der Druck laut Rechnung seit 70 Jahren im festen Bereich, unten ab Jahr 168, oben ab Jahr 143. Stimmt die Rechnung bis dahin, folgt der Rest aus dem Lean-Satz.

## Was man daraus nicht schließen darf

- **Die Raten sind künstlich.** Die Empfänglichkeit springt von einer Altersstufe zur nächsten mindestens um das 5-Millionenfache, manche Infektion dauert Jahrzehnte, und R0 liegt bei 14,5. Das Beispiel zeigt, was im Modell möglich ist, nicht was bei einer echten Krankheit geschieht. Es begründet keine Maßnahme.
- **Die Bedingung mit der 2 passt nicht auf Atemwegsinfekte.** Dort hält der Schutz meist viel länger als das Doppelte der Infektion (Zahlen mit Quellen: `../altersstruktur-realismus/BERICHT.md`, Abschnitt 3). Ob es dann ein Niveau gibt oder mehrere, sagt der Satz nicht.
- **Das Modell ist einfach:** eine Bevölkerung gleichbleibender Größe, niemand stirbt an der Krankheit, und wer wen ansteckt, hängt nur von der Empfänglichkeit des einen und der Ansteckungskraft des anderen ab.
- **Ob das neu ist, ist nicht belegt.** Mehrere Niveaus kannte man schon aus verwandten Modellen. Khan und Zaman melden 2018 für ein SIRS-Modell mit Alter genau ein Niveau bei R0 über 1. Wir kennen nur die Zusammenfassung und wissen nicht, ob es dasselbe Modell ist.

## Für die Prüfung

- **Beispiel:** `levelRates` in `lean/SIRS/AgeStructure/LevelsStatement.lean`. **Sätze:** `unique_equilibrium`, `convergence`, `two_levels`, `middle_level`, `sharp`, `threshold`. Klartext in `../altersstruktur-eindeutig-lean/`, `../altersstruktur-einpendeln-lean/` und `../altersstruktur-zwei-niveaus-lean/`. Grenze 2: `../altersstruktur-grenze-2-lean/` (Prüfung: `pruefungen/pr-316.md`), Umrechnen der Zeit: `pruefungen/altersstruktur-grenze-2-lean-aussage/BERICHT.md`, Abschnitt 4. Kurze Lebensspanne: `../altersstruktur-staedte/BERICHT.md`.
- **Genaue Voraussetzungen:** Modell und Annahmen der Arbeit von 2019, trennbare Kontakte, für „genau ein Niveau“ und das Einpendeln R0 > 1 und γ ≤ 2δ in fast jedem Alter. „Niveau“ heißt oben Gleichgewicht mit Infektion. Der feste Bereich ist [1/50, 1/20] unten und [3, 5] oben.
- **„Nahe genug“** heißt in Lean: in jedem Alter höchstens 1/1100 (unten) oder 1/7 (oben) der Menschen dieses Alters Abweichung.
- **Bild:** `code/figure.py`, Zahlen in `results/figure.txt`, mit drei Schrittweiten gleich bis auf 0,1 Prozentpunkte und 0,1 Jahre. Eine andere Sitzung hat Raten, Kurven und Zahlen am Stand `bd71dc5` mit eigenem Programm bestätigt (`pruefungen/pr-312.md`), ihre Befunde zum Text sind eingearbeitet. Danach geändert: die Stellen zur Grenze 2, weil der Lean-Beweis fertig ist.
- **Andere Zahlen als in `../altersstruktur-zwei-niveaus/BERICHT.md`:** Dort stehen 3 und 78 von 100. Diese Rechnung nahm in jedem Alter bis 70 gleich viele Menschen an. In Lean sterben Menschen ab 44 nach und nach, das Bild rechnet damit. Die Gleichgewichtswerte des Ansteckungsdrucks sind gleich.
