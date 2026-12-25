# Chen und Wu 2026 am Volltext: Enthält die Arbeit unser Ergebnis zu zwei Varianten?

Stand 25.12.2026, Claude Opus 5.6. Kein Prüfurteil. Eine andere Sitzung hat die erste Fassung gegengelesen (`pruefungen/pr-257.md`, Pull Request 259), ihre Befunde sind eingearbeitet.
Bo-Sheng Chen, Chang-Hong Wu, „Effects of host migration and travel loss on strain competition in a two-patch SIR model“,
J. Math. Biol. 92:72, online 17.4.2026, [10.1007/s00285-026-02397-z](https://doi.org/10.1007/s00285-026-02397-z), frei zugänglich.
Alle 42 Seiten samt Anhang A bis E gelesen. [E] = eigene, ungeprüfte Überlegung.

## 1. Ergebnis

**Teilweise, und nur in einem verwandten Modell.** Keiner unserer Lean-Sätze zu zwei Varianten steht dort.

| Unsere Aussage | Stand bei uns | Bei Chen und Wu |
|---|---|---|
| **Beide bleiben** (`persistenceTheorem`) | Lean, `pr-230` | **Gegenstück für zwei Orte und lebenslange Immunität**, im Beweis von Prop. 2.6 (S. 37–38). Was jede Variante allein tut, wird dort vorausgesetzt. Nachlassende Immunität und mehr als zwei Orte: nein |
| **Drei-Städte-Beispiel**: einziges gemeinsames Gleichgewicht, nicht stabil (`threeCityTheorem`) | Lean, `pr-213` | **nein.** Kein instabiles gemeinsames Gleichgewicht, keine Dauerwelle, auch nicht in den Simulationen |
| Beide bleiben im Drei-Städte-Beispiel (`threeCityPersistence`) | Lean, `pr-230` | **nein** |
| Fast jeder Start schwankt für immer (Satz 4) | Handbeweis | **nein** |
| Es gibt ein gemeinsames Gleichgewicht (Satz 3) | Handbeweis | Gegenstück für zwei Orte: Prop. 2.6, gleiche Einschränkung |
| Verdrängung (Punkt 1 in `zwei-varianten/ERGEBNIS.md`, F4) | behauptet | **teilweise**, in manchem weiter als wir: Theoreme 1 bis 3 |

**Folge:** Ein Grund, das Zwei-Varianten-Ergebnis fallen zu lassen, ist die Arbeit nicht. Zitiert werden müsste sie bei „beide bleiben“ und
bei der Verdrängung. Das Prinzip „gegenseitiges Eindringen heißt Dauer“ ist ohnehin bekannt (Hofbauer und Schreiber 2010, Qiu u. a. 2013).

## 2. Die Modelle

| | Chen und Wu, (1.1) und (1.3) | wir |
|---|---|---|
| Orte | genau 2 | beliebig viele |
| Verbindung | Menschen wandern, je Klasse eigene Raten, ein Teil stirbt unterwegs. Angesteckt wird nur vor Ort | niemand zieht um, angesteckt wird auch über Stadtgrenzen (W, M) |
| Immunität | lebenslang | lässt nach, Rate je Stadt und Variante |
| Nachschub an Empfänglichen | Geburten | Verlust der Immunität |
| Todesfälle | natürliche und durch die Krankheit | keine |
| Kreuzschutz | voll | voll |
| Raten der Varianten | je Ort verschieden | je Stadt verschieden |

Keines der Modelle enthält das andere: Bei uns gibt es keine Geburten und keine Wanderung, dort keine Rückkehr aus der Immunität und keine
Ansteckung über Ortsgrenzen. Kein Satz folgt also durch Einsetzen aus dem anderen.

**Der Abstand ist aber kleiner, als „lebenslang“ klingt [E].** Geburten liefern neue Empfängliche ähnlich wie nachlassende Immunität. Setzt man
im Drei-Städte-Beispiel lebenslange Immunität mit Geburts- und Sterberate 1/100 ein (Infektiosität endet weiter mit Rate 1), bleibt das gemeinsame
Gleichgewicht instabil, mit genau zwei Eigenwerten mit positivem Realteil. Das haben zwei getrennt geschriebene Programme exakt mit Brüchen gerechnet
(`chen_wu.py` und das des Lesers). Die Eigenwerte, 0,00471 ± 0,0201 i, sind fast wie mit nachlassender Immunität (0,00472 ± 0,0201 i). Es gilt mit unserer
Ansteckung über Stadtgrenzen, nicht mit der Wanderung von Chen und Wu, und ob Verläufe dann dauerhaft schwanken, ist nicht gezeigt. Ob ihr Modell so etwas auch kann, sagen sie nicht.
„Nur nachlassende Immunität macht Wellen“ sollten wir deshalb nicht schreiben.

## 3. Ihre Sätze, einer nach dem anderen

R0^k: Reproduktionszahl der Variante k. E1: Gleichgewicht nur mit Variante I, in beiden Orten. (M1): Infizierte **beider** Varianten wandern in
beide Richtungen. „Zieht alles an“ heißt dort: jeden Start im Inneren von Γ, also mit beiden Varianten in beiden Orten.

| Dort | Inhalt | Verhältnis zu uns |
|---|---|---|
| Prop. 2.1 bis 2.4 | Lösungen beschränkt; R0^k < 1 ⇒ Variante k stirbt aus; wann E1 existiert | Grundlagen, nicht unser Thema |
| Prop. 2.5 | R0^J < 1 < R0^I, Infizierte wandern in beide Richtungen ⇒ I bleibt auf Dauer | Gegenstück zu unserem Satz 1, Fall R1 ≤ 1 |
| **Theorem 1**, Kor. 2.1 | (M1), R0^I > 1, die Varianten wandern verschieden. E1 zieht alles an, wenn (H1) J in keinem Ort bei den Empfänglichen von E1 schneller wächst als I, (2.9) die Wanderströme der Gesunden und der Infizierten im gleichen Verhältnis stehen, und die Wanderraten eine von drei Ungleichungsketten erfüllen. Zum Grenzfall siehe Abschnitt 6 | Verdrängung. **Weiter als F4:** Ein Nachteil bei der Ansteckung darf durch längere Dauer ausgeglichen werden, und die Varianten dürfen verschieden wandern. **Enger:** zwei Orte, (2.9), keine Ansteckung über Grenzen, keine nachlassende Immunität |
| **Theorem 2** | Infizierte mit I wandern nicht, die mit J in beide Richtungen, lokales R0^I > 1 in beiden Orten, alle Reiseverluste echt größer als 0, (H1) und (2.11) ⇒ E1 zieht alles an | ebenso. Bei uns kein Gegenstück |
| **Theorem 3** | Kein Infizierter wandert, I hat in jedem Ort das größere lokale R0, und es ist > 1 ⇒ E1 zieht alles an. **Nur richtig, wenn es E1 gibt**, siehe Abschnitt 6 | Verdrängung mit Raten je Ort und beiden Vorteilen zugleich. Für diese Dinge war bei uns bisher vermerkt, Li u. a. 2022 enthalte sie nicht |
| **Prop. 2.6** | (M1), beide R0 > 1, (a) beide Eindringzahlen > 1, (b) und (c) jede Variante allein läuft in ihr Gleichgewicht ⇒ es gibt ein gemeinsames Gleichgewicht | siehe Abschnitt 4 |
| **Theorem 4** | (M1). Erfüllt ein gemeinsames Gleichgewicht bestimmte Gleichungen zwischen den Wanderströmen, zieht es alles an. Es fehlt eine Bedingung, siehe Abschnitt 6 | Bei uns kein Gegenstück. Die Gleichungen gelten nur ausnahmsweise. Kein Widerspruch zu unserem Beispiel, denn das Modell ist ein anderes |
| Abschnitt 3, nur Simulation | Größeres R0 gewinnt nicht immer; I gewinnt, beide, J gewinnt, beide, je nach Wanderrate | passt zu „kein einfaches vollständiges Kriterium“ in unserem Punkt 3 |
| S. 26 | Abhängigkeit vom Start nicht beobachtet, nicht ausgeschlossen. Netze mit mehr Orten: künftige Arbeit | Dass der Start entscheiden kann (Rest von Punkt 3), und Dauerwellen (Punkt 4) kommen nicht vor |

## 4. „Beide bleiben“ genauer

Prop. 2.6 nennt nur das gemeinsame Gleichgewicht. Bewiesen wird unterwegs mehr: Beide Varianten sind gleichmäßig persistent (S. 37–38), also
auf Dauer in beiden Orten über einer festen Schranke. Das ist die Aussage von Punkt 4 unseres `persistenceTheorem`, übertragen auf ihr Modell.

| | Chen und Wu | `persistenceTheorem` |
|---|---|---|
| Orte | 2 | beliebig viele |
| Verbindung | Infizierte beider Varianten wandern in beide Richtungen, (M1) | jede Stadt kann jede über Umwege anstecken, für beide Varianten |
| Immunität | lebenslang | nachlassend, je Stadt und Variante verschieden |
| Verhalten einer Variante allein | **vorausgesetzt**, (b) und (c) | **bewiesen**, aus dem Hauptsatz |
| Start | beide Varianten in beiden Orten vorhanden | jede Variante in mindestens einer Stadt |
| Werkzeug | Persistenzsätze von Thieme 1993 und Zhao 1995 | eigener Beweis, in Lean |

(b) und (c) sind dort nicht immer offen: Nach Remark 2.10 (S. 16) gelten sie, wenn Gesunde nicht wandern, oder unter einer Gleichung zwischen
den Wanderströmen, jeweils nach Li und Shuai 2009, Theorem 4.1. **Ohne Wanderung der Gesunden ist „beide bleiben“ dort also ohne
Zusatzannahme an das Verhalten einer Variante allein bewiesen**, sofern dieses Zitat trägt. (M1), beide R0 > 1 und beide Eindringzahlen > 1 bleiben nötig. Li und Shuai 2009 habe ich nicht gelesen.

## 5. Umgekehrt: Enthalten unsere Sätze etwas von ihnen?

Nein, wegen der Modelle. Nur der Gedanke aus F4 überträgt sich [E]: Wandern beide Varianten gleich, steckt I überall mindestens so stark an und dauert
mindestens so lange, mit einem echten Vorteil, dann fällt J/I und J verschwindet, wenn I bleibt, bei beliebig vielen Orten und ohne (2.9).
Theorem 1 schließt gleiche Wanderung ausdrücklich aus. Nicht ausgeführt, und nah an Li u. a. 2022, Satz 3.

## 6. Beim Zitieren zu beachten: drei Sätze gelten nicht wörtlich [E]

Meine Lesart, exakt nachgerechnet. Der Leser hat die Beispiele zu Theorem 1, Fall (2), und zu Theorem 4 bestätigt und die zu Theorem 1, Fall (1), und
Theorem 3 gefunden; die habe ich nachgerechnet. Unser Vergleich hängt nicht daran. Überall d = 1. Programm: `verallgemeinerung/zwei-varianten/code/chen_wu.py`.

- **Theorem 3: E1 muss es nicht geben.** Das betrifft nicht nur Grenzfälle. Λ = 2, β^I = 4, β^J = 3, α + γ = 1 in beiden Orten, m12^S = 1, m21^S = 6, sonst
  keine Wanderung, kein Reiseverlust. Dann ist R0^I = (3/2, 13/2) und R0^J = (9/8, 39/8), die Voraussetzungen sind also erfüllt. E1 bräuchte aber I1 = −1/2.
  Zu viele Gesunde wandern aus Ort 1 ab, dort stirbt I aus. Die Arbeit zeigt so etwas selbst, bei Theorem 2 (Tabelle 3, Abb. 6c).
  Setzt man voraus, dass es E1 gibt, finden weder der Leser noch ich eine Lücke. Meine erste Fassung nannte Theorem 3 zu Unrecht nicht betroffen.
- **Theorem 1 und Korollar 2.1 können scheitern, wenn (H1) in beiden Orten mit Gleichheit gilt.** Beide Beispiele ohne Reiseverlust, Gesunde wandern nicht.
  - Fall (1) und Kor. 2.1: Λ = 3, β^I = (2, 2), β^J = (2, 4), α^I + γ^I = (1, 1), α^J + γ^J = (1, 3), m12 = 1 für beide, m21^I = 1 = m\*, m21^J = 1/2.
    Jeder Punkt S = 1, I = (1 − 2t)(1, 1), J = t(2, 1) ist ein Gleichgewicht.
  - Fall (2): Λ = 2, β = 3, α + γ = 1, alle Wanderraten 1 für I und 2 für J. Jede Aufteilung von I + J = 2/3 bei S = 2/3 ist ein Gleichgewicht.
  - Lücke: S. 35 wird I = I\* geschlossen, bevor J = 0 feststeht. Ist (H1) in einem Ort streng, tritt das nicht auf.
- **Theorem 4: Es fehlt eine Bedingung.** Lücke: Aus L' = 0 folgt nicht X = E3 (S. 40). Nötig ist β1^I I1 · β2^J J2 ≠ β2^I I2 · β1^J J1 in E3. Unter den
  Gleichungen des Theorems heißt das β1^I β2^J m21^J m12^I ≠ β2^I β1^J m21^I m12^J. Sonst liegt E3 auf einer Strecke von Gleichgewichten.
  - Bei völlig gleichen Varianten fehlt die Bedingung immer: Λ = 2, β = 3, α + γ = 1, alle Wanderraten der Infizierten 1, ε = 1/10. Bei S = 7/10 ist jede
    Aufteilung von I + J = 13/21 ein Gleichgewicht.
  - Verschiedene Varianten reichen auch: ebenso, aber ε = 0, β^J = 6 und α^J + γ^J = 3. Jeder Punkt S = 2/3, I = 2/3 − 2t, J = t ist ein Gleichgewicht.
  - Allgemein scheitert der Satz bei gleichem β^J/β^I in beiden Orten **dann, wenn auch m21/m12 für beide Varianten gleich ist**. Hier weiche ich vom
    Bericht des Lesers ab, der die zweite Hälfte weglässt. Beispiel: Λ = (5, 7), β = 2 und α + γ = 1 für beide, m12 = 1 für beide, m21^I = 1, m21^J = 2.
    S = (1, 1), I = (1, 1), J = (1, 2) erfüllt die Gleichungen des Theorems, β^J/β^I ist überall 1, und die fehlende Bedingung gilt trotzdem.

Theorem 2 betrifft das nicht: E1 ist dort vorausgesetzt, und die Reiseverluste sind echt größer als 0.

## 7. Zitierte Arbeiten, die uns berühren könnten

| Arbeit | Lesestand | Verhältnis |
|---|---|---|
| Qiu, Kong, Li, Martcheva 2013, 10.1016/j.jmaa.2013.03.042 | in früherer Runde, Modell und einschlägige Abschnitte (`zwei-varianten-beide-bleiben/HERLEITUNGEN.md`, Abschnitt 10) | bleibt die nächste Vorarbeit zu „beide bleiben“: beliebig viele Orte, ohne Immunität |
| Doumatè, Issa, Salako 2024 (arXiv 2308.10348) | in früherer Runde, wesentliche Teile | zwei Varianten in Orten, ohne Immunität |
| Dénes, Muroya, Röst 2020, 10.1002/mma.6636 | arXiv-Fassung 1805.06552 gelesen, ohne die Beweise zu prüfen | viele Varianten und Orte, ohne Immunität. Stärkere Varianten übernehmen Infizierte der schwächeren, dadurch lässt sich das System stufenweise lösen. Alles läuft in ein Gleichgewicht. Keine Überschneidung |
| Li und Shuai 2009, Can. Appl. Math. Q. 17, 175–187 | **nicht gelesen** | eine Variante, lebenslange Immunität, viele Orte. Trägt (b) und (c), siehe Abschnitt 4 |
| Brauer, van den Driessche, Wang 2008, 10.1016/j.mbs.2008.05.001 | nur Referat in zbMATH und Suchauszug | Schwingungen in zwei Orten, aber **eine** Variante und Immunität von fester Dauer. Berührt Wellen allgemein, nicht unser Ergebnis zu zwei Varianten |
| Lou und Salako 2023, 10.1016/j.jde.2023.06.018 | nur Titel und Erwähnung bei Chen und Wu | mehrere Varianten, Ausbreitung im stetigen Raum, dort als SIS genannt |
| Ducasse und Nordmann 2023, 10.1007/s00285-023-01950-4 | nur Abstract | mehrere Varianten, SIR im stetigen Raum, eine einzelne Welle zieht durch |
| Bremermann und Thieme 1989 | wie bisher nur Beschreibung | ein Ort, Verdrängung |

In Semantic Scholar ist bis heute keine Arbeit verzeichnet, die Chen und Wu zitiert. Die Liste dort ist unvollständig: Avram (arXiv 2611.35346) tut es und
wertet nur ihre Gleichungen aus. Eine allgemeine neue Suche habe ich nicht gemacht. **Die gestoppte Suche nach Dauerwellen bleibt eine Lücke.**

## 8. Vorschlag für einen Text, falls es je eine Einreichung gibt

> For two patches with two-way migration of infected hosts, births and lifelong immunity, Chen and Wu (2026) prove uniform persistence of both strains when each has
> a basic reproduction number above 1 and can invade the other's equilibrium, assuming that each strain alone converges to its equilibrium. Our model has waning immunity and infection
> between cities instead, and neither model contains the other.
