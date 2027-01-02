# Eintrag 4: Lesefassung für Justus

1.1.2027, Claude Opus 5.6 (KI). Nichts eingereicht. Titel und Abstract warten auf deine Freigabe. **Neu gegenüber der Fassung vom 27.12.:** Punkt 2 (gemischter Schutz und Tod durch die Krankheit), Punkt 3 (Schutz, der in zwei Schritten verloren geht), ein Absatz zu wirklichkeitsnäheren Ansteckungsverläufen und mehr frühere Arbeiten. Der Titel ist gleich geblieben. Die Lean-Beweise zu Punkt 2 und 3 haben andere Sitzungen desselben KI-Modells geprüft und angenommen. Den Text zu Punkt 2 und 3 hat dieselbe Sitzung vorab gelesen wie den Rest des Eintrags, der Bericht dazu steht in `pruefungen/eintrag-sirs-einpendeln.md`, Abschnitt 11. Der volle Lauf auf GitHub gehört zu Pull Request 417. Gemergt wird nur, wenn er grün ist. Kein Mathematiker hat Beweise oder Text gelesen.

## Worum es geht

Manche Infektionen bekommt man immer wieder, weil der Schutz nachlässt. Oft kommen sie erst in Wellen. Werden die Wellen kleiner, bis die Infektion auf einem festen Niveau bleibt? Oder können sie für immer weitergehen, auch ohne Jahreszeiten und neue Varianten?

**Die Antwort im Modell:** Viel hängt davon ab, wie unterschiedlich lange der Schutz bei verschiedenen Menschen hält. Der Mittelwert allein reicht nicht.

## Was bewiesen ist

Alle fünf Punkte sind in Lean bewiesen, einem Programm, das Beweise Schritt für Schritt prüft. Sie gelten für R0 über 1.

**1. Gewöhnlicher Schutz: Die Infektion pendelt sich immer ein.** Gewöhnlich heißt: wie im üblichen SIRS-Modell. Nach der Ansteckung kommen zwei Phasen, die bei jedem verschieden lange dauern, danach ist man wieder voll empfänglich.
- Wann jemand ansteckend ist, spielt keine Rolle, solange er selbst noch geschützt ist.
- Es gilt auch mit Geburten und Todesfällen und in Netzen aus Städten, wenn die Infektion von jeder Stadt in jede gelangen kann.
- Es gilt auch, wenn Menschen vorsichtiger werden, je größer die Ansteckungsgefahr gerade ist. Bedingung: Sie reagieren sofort auf die augenblickliche Gefahr und nie so stark, dass mehr Ansteckende weniger Menschen anstecken.
- Es gilt auch in einem bekannten Modell mit fester Verzögerung und Sättigung, System (6.1) von Enatsu, Nakata und Muroya (2012). Sättigung heißt: Viele Ansteckende wirken weniger als proportional. Dort war das Einpendeln bewiesen, wenn der Schutz schnell genug oder langsam genug verloren geht. Den übrigen Fall nannten die Autoren ein offenes Problem. Für dieses System zeigen wir es für jede positive Rate des Schutzverlusts, jede Verzögerung und jeden Start mit Infektion. Wer nahe am Gleichgewicht startet, bleibt auch nahe („global asymptotisch stabil“).

**2. Kurzer, langer und lebenslanger Schutz gemischt, auch mit Tod durch die Krankheit: Die Infektion pendelt sich immer ein.**
- Nach jeder Ansteckung entscheidet der Zufall neu, welche Art Schutz folgt. Es sind keine festen Gruppen von Menschen, von denen manche immer lange geschützt sind.
- Es gibt endlich viele Arten, und jede endet mit ihrer eigenen konstanten Rate oder nie. Wie viele es sind, wie lange sie halten und wie selten sie sind, spielt keine Rolle. Auch wenn nur wenige an der Krankheit sterben, gilt der Satz.
- Lebenslanger Schutz und Tod durch die Krankheit gehen nur mit Geburten und natürlichen Todesfällen.
- Wann jemand ansteckend ist, spielt wieder keine Rolle, solange er selbst noch geschützt ist. Es gilt für eine Bevölkerung, nicht für Netze.

**3. Schutz, der in zwei Schritten verloren geht: Die Infektion pendelt sich immer ein.**
- Anders als in Punkt 1 schützt die zweite Phase nur teilweise: Man ist erst voll geschützt, dann teilweise, dann gar nicht mehr. Teilweise heißt: Man steckt sich langsamer an als ohne Schutz, zum Beispiel halb so schnell. Wie gut der Teilschutz ist, spielt keine Rolle.
- Eine neue Ansteckung bringt den vollen Schutz zurück.
- Wann man ansteckend ist, spielt keine Rolle, solange man selbst noch voll geschützt ist.
- Es gilt für eine Bevölkerung ohne Geburten und Todesfälle.

**4. Alle genau gleich lang geschützt: Es kann für immer Wellen geben.** Es gibt Beispiele, in denen dieselbe Welle immer wiederkommt. Tauscht man dort nur die Art des Schutzes gegen den gewöhnlichen aus, pendelt sich die Infektion ein. R0, mittlere Schutzdauer, mittlerer Ansteckungsverlauf und die Zahl der früheren Ansteckungen bleiben gleich.

**5. Wo die Grenze liegt.** Gemessen wird, um wie viel Prozent ihres Mittelwerts die Schutzdauer von Mensch zu Mensch schwankt (Standardabweichung durch Mittelwert). Bei Gammaverteilungen, einer üblichen Familie, liegt die genaue Grenze bei rund 71 %:
- **Ab 71 % pendelt sich jede Infektion ein,** egal wann Menschen ansteckend sind.
- **Unter 71 % sind Dauerwellen möglich.** Bewiesen ist das nur für einen passend gebauten, künstlichen Ansteckungsverlauf und nur für R0 knapp über 1. Bei manchen anderen Verläufen pendelt sich die Infektion in Rechnungen auch dort ein.

Ein Beispiel: Hält der Schutz im Mittel 12 Monate, bedeuten 71 % eine Standardabweichung von rund 8,5 Monaten.

Bei anderen Verteilungen gilt diese Grenze nicht. Dort ist nur bewiesen: Schwankt der Schutz um höchstens 48 %, sind solche Wellen möglich. Punkt 5 gilt für eine Bevölkerung ohne Geburten und Todesfälle.

**Gerechnet, nicht bewiesen:** Bei wirklichkeitsnäheren Ansteckungsverläufen liegt die Grenze für kleine Störungen deutlich tiefer. Dauert der Schutz im Mittel mindestens 50-mal so lang wie der Abstand von einer Ansteckung zur nächsten, sind es höchstens etwa 38 %, bei 100-mal etwa 20 % (R0 von 2, 3 und 5). Für große Ausbrüche gilt das nicht als Regel, dort können in der Rechnung Wellen bleiben, obwohl kleine Störungen abklingen. Das steht nur im ausführlichen Text, nicht im Abstract.

## Was man daraus schließen darf

- Die mittlere Schutzdauer sagt nicht, ob sich eine Infektion einpendelt.
- Bei gewöhnlichem Schutz erklären weder der Zeitpunkt der Ansteckung noch Vorsicht, die sofort und maßvoll auf die augenblickliche Gefahr reagiert, Wellen, die nie abklingen. Etwas anderes muss dazukommen. Infrage kommen Jahreszeiten, neue Varianten, verspätete Reaktionen oder ein Schutz, der bei allen fast gleich lang hält.

## Was man nicht daraus schließen darf

- **Für echte Krankheiten folgt nichts.** Dort lässt der Schutz meist allmählich nach, im Modell endet er auf einen Schlag oder, in Punkt 3, in zwei Schritten.
- Eine Krankheit mit wenig schwankendem Schutz muss keine Wellen haben.
- Für Vorsicht, die sich nach gemeldeten Fällen, neuen Ansteckungen oder Todesfällen richtet, ist nichts bewiesen.
- Der Satz zur festen Verzögerung gilt nicht für das allgemeine Modell von Enatsu, Nakata und Muroya mit verteilten Verzögerungen (von Mensch zu Mensch verschieden) und anderen Ansteckungsgesetzen. Verwandte offene Fragen in zwei weiteren Arbeiten sind allgemeiner und nicht beantwortet.
- Wie lange das Einpendeln dauert und ob die Dauerwellen eine Störung überstehen, sagen die Sätze nicht.
- Nicht enthalten sind andere Formen von allmählich nachlassendem Schutz, etwa bei allen gleich schnell, Zufallsschwankungen, Reisen zwischen Städten und Modelle, in denen die Genesung erst nach der Latenzzeit beginnt (SEIRS).

## Bilder

Alle Kurven sind gerechnet, nicht bewiesen.
- [Bild 1](figure/three-courses.png): Drei verschiedene Ansteckungsverläufe mit R0 = 3 enden auf demselben Niveau.
- [Bild 2](figure/fixed-protection.png), links: rund 10 Tage ansteckend, danach 13 Tage immun, R0 rund 3,4. Etwa alle 33 Tage kommt dieselbe Welle. Mit gewöhnlichem Schutz pendelt es sich ein. Rechts: was bewiesen ist, sortiert nach der Schwankung.

Zwei Rechnungen zur Einordnung: „R0 knapp über 1“ reicht bei 58 % Schwankung bis etwa 1,31, bei 67 % nur bis etwa 1,03. Und auch bei fester Schutzdauer gibt es Werte, bei denen sich die Infektion in der Simulation einpendelt.

## Was andere schon hatten

- **Drei Arbeiten könnten Teile von Punkt 1 schon enthalten:** Huo, Yang und Xiang (2019), Peng und Yang (2020) und Muroya, Kuniya und Enatsu (2015). Wir kennen nur Abstracts oder Referate, das steht offen im Text.
- Einpendeln unter Bedingungen an die Raten ist bekannt, auch mit Vorsicht oder Sättigung in einem ähnlichen Modell.
- Ob jemand den offengelassenen Fall im System (6.1) schon vor uns gelöst hat, wissen wir nicht. Gefunden haben wir nichts, die Suche hat aber Lücken. Vier möglicherweise einschlägige Arbeiten haben wir nicht im Volltext gelesen (Tang u. a. 2016, Kaddar u. a. 2016, Bai und Mu 2018, Peng und Yang 2020).
- **Zu Punkt 2 ist viel bekannt.** Ist man während der ansteckenden Phase immer gleich ansteckend, folgt das Einpendeln aus einem Satz von Thieme und van den Driessche (1999), für jedes R0 über 1. Sind alle lebenslang geschützt, ist es für beliebige Ansteckungsverläufe bekannt. Unser Satz betrifft beliebige Ansteckungsverläufe bei jeder Mischung. Eine Arbeit mit ähnlichem Modell (Skakauskas und Ambrazevičius 2023) haben wir nicht gelesen.
- **Zu Punkt 3** könnten Thieme und Yang (2002) den Fall gleich bleibender Ansteckungsfähigkeit schon haben. Wir kennen nur das Abstract.
- Dauerwellen bei fester Schutzdauer sind seit Anfang der 1980er Jahre bekannt. Zu Gammaverteilungen gab es Rechnungen (Gonçalves, Abramson und Gomes 2011; Scarabel, Coldwell und Cassidy 2026). Die zweite Arbeit kommt unserer Hauptaussage nahe: Die Form der Verteilung entscheidet stark über die Stabilität, auch bei gleichem R0 und gleicher mittlerer Dauer.
- Eine ältere Arbeit zur Schwankung von Verzögerungen (Anderson 1993) haben wir nicht gelesen. Ob die 48 % dort schon stehen, wissen wir nicht.

Dass unsere Ergebnisse neu sind, behaupten wir nirgends.

## Dein Anteil im Text

Wie bisher: Du hast das Projekt gestartet, Ziele festgelegt und entscheidest über die Veröffentlichung. Keine Beweisidee kam von dir. Die Hauptarbeit hat das KI-Modell gemacht. Verfasser und Prüfer sind dasselbe KI-Modell in getrennten Sitzungen.

Die ausführliche Erklärung auf Englisch steht in [`EXPLAINER.md`](EXPLAINER.md).

---

## Titel

**Englisch (Vorschlag):** When does an infection with waning immunity settle? The role of variation in the time of protection

**Deutsch:** Wann pendelt sich eine Infektion mit nachlassender Immunität ein? Welche Rolle die Schwankung der Schutzdauer spielt

## Abstract, englisch (Vorschlag)

People catch an infection, recover, are protected for a while and can catch it again. Does such an infection settle at a fixed level, or can it come back in waves forever? In the models here much depends on how much the time of protection varies from person to person.

We prove in Lean 4, for a basic reproduction number R0 above 1:

1. Ordinary protection: the infection always settles. As in the ordinary SIRS model, a person passes through two phases after an infection, each ending at a constant rate, so that its length is random, and is then fully susceptible again. It does not matter when people are infectious, as long as infectiousness is bounded and ends with their protection at the latest. This also holds with births and deaths, and in networks of cities if the infection can get from every city to every city, perhaps through others. It remains true if people become more careful as the risk of infection around them grows, provided that they react to the present risk without delay and that more infectious people never infect fewer. We also treat a known model with a fixed delay and saturation (many infectious people have less than a proportional effect), system (6.1) of Enatsu, Nakata and Muroya (Acta Math. Sci. 2012). For every delay and every positive rate of losing protection its equilibrium with infection is globally asymptotically stable: every start with infection leads to it, and courses that start near it stay near it. This includes the case left open there for this system, but not the paper's general model with distributed delays and other laws of infection.

2. Mixed protection and deaths from the disease: the infection always settles. After every infection chance decides anew which kind of protection follows. Each of finitely many kinds ends at its own constant rate, or never, and a person may also die of the disease. Again, within the same limits as in 1, it does not matter when people are infectious; for constant infectiousness this was already known (see below). This is for one population. Lifelong protection and deaths from the disease need births, at a constant rate, and natural deaths.

3. Protection that is lost in two steps: the infection always settles. Unlike in 1, protection is only partial in the second phase: after an infection a person is fully protected, then partly, and then not at all. Both phases of protection end at constant rates. In the second one the person is infected at a fixed fraction of the usual rate, which may be any number strictly between 0 and 1, and a new infection brings back full protection. It does not matter when people are infectious, as long as they infect others only while they are fully protected. This is for one closed population, without deaths.

4. Everybody protected for exactly the same time: the infection need not settle. There are examples, in one closed population, in which the same wave repeats itself forever. Replace only the kind of protection by that of 1, keep R0, the mean infectiousness at every time after the infection, the past infections and the mean time of protection, and the infection settles.

5. Where the limit lies. We measure variation as the standard deviation of the time of protection divided by its mean, in one closed population. For gamma distributions, a common family, the exact limit is about 71% (shape 2). From there on every infection settles, whenever people are infectious. Below it, waves that never end are possible: we prove them for infectiousness constructed to fit and for R0 slightly above 1. For any other distribution there are such waves if the variation is at most 48.34%.

What this means: in these models the mean time of protection is not enough to tell whether an infection settles. With ordinary protection, neither the timing of infectiousness nor such caution keeps waves going forever. What does not follow: anything about a real disease. We do not say how long settling takes or whether the waves are stable. Seasons, random fluctuations, new variants and other kinds of gradual loss of protection are left out, as are models in which recovery begins only after the latent period (SEIRS). Deaths from the disease are included only in 2.

Known before: waves with protection of fixed length, since the early 1980s; numerical results for gamma distributions (Gonçalves, Abramson and Gomes 2011; Scarabel, Coldwell and Cassidy 2026); settling under conditions on the rates (Chen, Yang and Zhang 2014; Enatsu, Nakata and Muroya 2012). If infectiousness is constant during the infectious phase, the convergence in 2, with births and deaths, follows from a theorem of Thieme and van den Driessche (1999), for every R0 above 1. That theorem allows other distributions of the time of protection, too; 2 in turn allows infectiousness that varies with the time since infection. If everybody is protected for life, this, too, was known (Meehan and others 2019). For constant infectiousness, Thieme and Yang (2002) give conditions for stability, also for every start, when protection is lost gradually; we have read only the abstract and do not know whether they cover 3. Three related papers are known to us only through abstracts or reviews and may contain parts of 1: Huo, Yang and Xiang (2019), Peng and Yang (2020), Muroya, Kuniya and Enatsu (2015). Some papers that may be relevant to the model with a fixed delay we have not read in full. We do not claim that our results were unknown.

An AI model wrote statements, proofs and texts. Lean accepts the proofs without gaps, with standard axioms only. Other sessions of the same AI model reviewed them. No mathematician has checked the proofs, this text, or whether both agree.

## Abstract, deutsch (nur zum Lesen)

Menschen stecken sich an, werden gesund, sind eine Weile geschützt und können sich erneut anstecken. Pendelt sich so eine Infektion auf einem festen Niveau ein, oder kann sie für immer in Wellen wiederkommen? In den Modellen hier hängt viel davon ab, wie stark die Schutzdauer von Mensch zu Mensch schwankt.

Wir beweisen in Lean 4, für eine Basisreproduktionszahl R0 über 1:

1. Gewöhnlicher Schutz: Die Infektion pendelt sich immer ein. Wie im gewöhnlichen SIRS-Modell durchläuft ein Mensch nach der Ansteckung zwei Phasen, die jeweils mit konstanter Rate enden, also zufällig lang sind, und ist danach wieder voll empfänglich. Wann jemand ansteckend ist, spielt keine Rolle, solange die Ansteckungsfähigkeit beschränkt ist und spätestens mit dem Schutz endet. Das gilt auch mit Geburten und Todesfällen und in Netzen von Städten, wenn die Infektion von jeder Stadt in jede gelangen kann, auch über andere. Es gilt weiter, wenn Menschen vorsichtiger werden, je größer die Ansteckungsgefahr um sie herum ist, sofern sie auf die augenblickliche Gefahr ohne Verzögerung reagieren und mehr Ansteckende nie weniger Menschen anstecken. Wir behandeln auch ein bekanntes Modell mit fester Verzögerung und Sättigung (viele Ansteckende wirken weniger als proportional), System (6.1) von Enatsu, Nakata und Muroya (Acta Math. Sci. 2012). Für jede Verzögerung und jede positive Rate des Schutzverlusts ist sein Gleichgewicht mit Infektion global asymptotisch stabil: Jeder Start mit Infektion führt dorthin, und Verläufe, die nahe daran starten, bleiben nahe. Das schließt den dort für dieses System offengelassenen Fall ein, nicht aber das allgemeine Modell der Arbeit mit verteilten Verzögerungen und anderen Ansteckungsgesetzen.

2. Gemischter Schutz und Tod durch die Krankheit: Die Infektion pendelt sich immer ein. Nach jeder Ansteckung entscheidet der Zufall neu, welche Art Schutz folgt. Jede von endlich vielen Arten endet mit einer eigenen konstanten Rate oder nie, und man kann auch an der Krankheit sterben. Auch hier spielt es unter denselben Einschränkungen wie in 1 keine Rolle, wann jemand ansteckend ist; für konstante Ansteckungsfähigkeit war das schon bekannt (siehe unten). Das gilt für eine Bevölkerung. Lebenslanger Schutz und Tod durch die Krankheit setzen Geburten mit konstanter Rate und natürliche Todesfälle voraus.

3. Schutz, der in zwei Schritten verloren geht: Die Infektion pendelt sich immer ein. Anders als in 1 schützt die zweite Phase nur teilweise: Nach einer Ansteckung ist man erst voll geschützt, dann teilweise, dann gar nicht mehr. Beide Schutzphasen enden mit konstanten Raten. In der zweiten steckt man sich mit einem festen Bruchteil der üblichen Rate an, der jede Zahl zwischen 0 und 1 sein darf, beide ausgenommen, und eine neue Ansteckung bringt den vollen Schutz zurück. Wann man ansteckend ist, spielt keine Rolle, solange man andere nur ansteckt, während man selbst voll geschützt ist. Das gilt für eine geschlossene Bevölkerung ohne Todesfälle.

4. Alle genau gleich lang geschützt: Die Infektion muss sich nicht einpendeln. Es gibt Beispiele, in einer geschlossenen Bevölkerung, in denen sich dieselbe Welle für immer wiederholt. Ersetzt man nur die Art des Schutzes durch die aus 1 und behält R0, den mittleren Ansteckungsverlauf, die früheren Ansteckungen und die mittlere Schutzdauer bei, pendelt sich die Infektion ein.

5. Wo die Grenze liegt. Als Schwankung nehmen wir die Standardabweichung der Schutzdauer geteilt durch ihren Mittelwert, in einer geschlossenen Bevölkerung. Bei Gammaverteilungen, einer üblichen Familie, liegt die genaue Grenze bei etwa 71 % (Form 2). Ab dort pendelt sich jede Infektion ein, egal wann Menschen ansteckend sind. Darunter sind Wellen möglich, die nie enden: Wir beweisen sie für einen passend gebauten Verlauf der Ansteckungsfähigkeit und für R0 knapp über 1. Bei jeder anderen Verteilung gibt es solche Wellen, wenn die Schwankung höchstens 48,34 % beträgt.

Was das heißt: In diesen Modellen reicht die mittlere Schutzdauer nicht aus, um zu sagen, ob sich eine Infektion einpendelt. Bei gewöhnlichem Schutz halten weder der Zeitpunkt, zu dem jemand ansteckend ist, noch solche Vorsicht Wellen für immer in Gang. Was nicht folgt: irgendetwas über eine echte Krankheit. Wir sagen nicht, wie lange das Einpendeln dauert oder ob die Wellen stabil sind. Jahreszeiten, Zufallsschwankungen, neue Varianten und andere Formen von allmählichem Verlust des Schutzes fehlen, ebenso Modelle, in denen die Genesung erst nach der Latenzzeit beginnt (SEIRS). Tod durch die Krankheit ist nur in 2 enthalten.

Vorher bekannt: Wellen bei fester Schutzdauer, seit Anfang der 1980er Jahre; numerische Ergebnisse zu Gammaverteilungen (Gonçalves, Abramson und Gomes 2011; Scarabel, Coldwell und Cassidy 2026); Einpendeln unter Bedingungen an die Raten (Chen, Yang und Zhang 2014; Enatsu, Nakata und Muroya 2012). Ist die Ansteckungsfähigkeit während der ansteckenden Phase konstant, folgt das Einpendeln in 2, mit Geburten und Todesfällen, aus einem Satz von Thieme und van den Driessche (1999), für jedes R0 über 1. Dieser Satz erlaubt auch andere Verteilungen der Schutzdauer; 2 erlaubt dafür eine Ansteckungsfähigkeit, die sich mit der Zeit seit der Ansteckung ändert. Sind alle lebenslang geschützt, war auch das schon bekannt (Meehan u. a. 2019). Für konstante Ansteckungsfähigkeit geben Thieme und Yang (2002) Bedingungen für Stabilität an, auch für jeden Start, wenn der Schutz allmählich verloren geht; wir haben nur das Abstract gelesen und wissen nicht, ob sie Punkt 3 erfassen. Drei verwandte Arbeiten kennen wir nur aus Abstracts oder Referaten, sie könnten Teile von 1 enthalten: Huo, Yang und Xiang (2019), Peng und Yang (2020), Muroya, Kuniya und Enatsu (2015). Einige Arbeiten, die für das Modell mit fester Verzögerung wichtig sein könnten, haben wir nicht im Volltext gelesen. Wir behaupten nicht, dass unsere Ergebnisse unbekannt waren.

Ein KI-Modell hat Aussagen, Beweise und Texte geschrieben. Lean nimmt die Beweise ohne Lücken an, nur mit den üblichen Axiomen. Andere Sitzungen desselben KI-Modells haben sie geprüft. Kein Mathematiker hat die Beweise geprüft, auch nicht diesen Text oder ob beides übereinstimmt.
