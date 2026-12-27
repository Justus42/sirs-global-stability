# Eintrag 4 (SIRS, nachlassende Immunität): Lesefassung für Justus

Entwurf, 27.12.2026, Claude Opus 5.6 (KI). Nichts eingereicht. Titel und Abstract sind vorläufig, zur Freigabe kommen sie erst, wenn der Inhalt feststeht. Kein Mathematiker hat Beweise oder Text gelesen, und diesen Eintrag hat noch keine andere Sitzung gegengelesen.

**Die Frage.** Manche Infektionen kann man immer wieder bekommen, weil der Schutz nachlässt. Oft kommen sie erst in Wellen. Klingen die Wellen ab, bis die Infektion auf einem festen Niveau bleibt? Oder können sie für immer weitergehen, auch ohne Jahreszeiten und neue Varianten?

**Die Antwort im Modell.** Viel hängt davon ab, wie unterschiedlich lange der Schutz von Mensch zu Mensch hält. Wann nach der Ansteckung jemand ansteckend ist, entscheidet allein nicht.

**Was in Lean bewiesen ist** (Lean ist ein Programm, das Beweise Schritt für Schritt prüft). **Der volle Lauf auf GitHub steht für diesen Eintrag noch aus.**

1. **Gewöhnlicher Schutz: Die Infektion pendelt sich immer ein.** Nach der Ansteckung kommen zwei Phasen, die jeweils mit konstanter Rate enden, also verschieden lange dauern. Danach ist man wieder voll empfänglich. Das ist der Schutz des gewöhnlichen SIRS-Modells. Ist R0 über 1, gibt es genau ein Niveau mit Infektion, und jeder Verlauf läuft dorthin, wenn die am Anfang Infizierten noch jemanden anstecken können. Es ist egal, wann jemand ansteckend ist, solange er selbst noch geschützt ist, und wie lange Infektion und Schutz im Mittel dauern. Zu jedem Start gibt es genau einen Verlauf.
2. **Netze aus Städten.** Dasselbe gilt, wenn die Infektion von jeder Stadt in jede andere gelangen kann, vielleicht über weitere. Jede Stadt darf eigene Raten haben.
3. **Alle genau gleich lang geschützt: Es gibt Wellen, die nie aufhören.** Im Beispiel ist jeder genau gleich lang und gleich stark ansteckend, danach eine feste Zeit immun und dann auf einen Schlag wieder voll empfänglich. Für bestimmte Werte wiederholt sich dieselbe Welle für immer. In einem Beispiel dauert der Schutz ab der Ansteckung 2,2- bis 2,4-mal so lange wie die ansteckende Zeit, und R0 liegt zwischen 3,2 und 3,6. **Tauscht man nur die Art des Schutzes aus, pendelt sich die Infektion ein.** Gleich bleiben dabei R0, die mittlere Schutzdauer, der mittlere Ansteckungsverlauf und die Zahl der früheren Ansteckungen.
4. **Wenig Schwankung: Dauerwellen sind möglich.** Schwankt die Schutzdauer von Mensch zu Mensch um höchstens 48,34 % ihres Mittelwerts, gibt es einen passend gebauten Ansteckungsverlauf mit Wellen, die nie aufhören. Bei Gammaverteilungen, einer üblichen Familie, gilt das unter 71 %. **Bewiesen ist das nur für R0 knapp über 1**, und der Ansteckungsverlauf ist künstlich.
5. **Vorsicht bei hohen Fallzahlen ändert an Punkt 1 und 2 nichts.** Menschen dürfen vorsichtiger werden, wenn es viele Fälle gibt. Dann steigt die Ansteckungsrate langsamer als die Zahl der Ansteckenden. Bei R0 über 1 pendelt sich trotzdem alles ein, auch in Netzen und mit Geburten und Todesfällen. **Zwei Bedingungen:** Die Vorsicht wirkt sofort, und sie ist nie so stark, dass mehr Ansteckende weniger Menschen anstecken.

Sind die beiden Phasen aus Punkt 1 im Mittel gleich lang, schwankt der Schutz genau um 71 %. Der Satz aus Punkt 1 schließt also genau an Punkt 4 an.

> **Noch offen:** Bei Gammaverteilungen soll dazukommen, dass sich ab 71 % alles einpendelt. Der Lean-Beweis dafür ist fertig, aber noch nicht geprüft.

**Was man daraus schließen darf.** Bei gewöhnlichem Schutz erklären weder der Zeitpunkt der Ansteckung noch Vorsicht, die sofort wirkt und nicht überschießt, Wellen, die nie abklingen. Es muss etwas dazukommen. Infrage kommen Jahreszeiten, neue Varianten, verspätete oder überschießende Reaktionen oder ein Schutz, der bei allen fast gleich lang hält. Dass eines davon im Einzelfall die Ursache ist, sagen die Sätze nicht. Die mittlere Schutzdauer allein sagt nicht, ob sich eine Infektion einpendelt.

**Was man nicht schließen darf.** Für echte Krankheiten folgt nichts, dort lässt der Schutz meist allmählich nach. Dass eine Krankheit mit wenig schwankendem Schutz Wellen hat, folgt auch nicht. Die Sätze sagen nicht, für welche Werte es Wellen gibt, ob sie eine Störung überstehen und wie lange das Einpendeln dauert. Nicht enthalten sind auch Modelle, in denen die Genesung erst nach der Latenzzeit beginnt (SEIRS), Tod durch die Krankheit, Zufall und Reisen zwischen Städten.

**Nur gerechnet, nicht bewiesen:**
- [Bild 1](figure/three-courses.png): Drei verschiedene Ansteckungsverläufe bei R0 = 3 enden auf demselben Niveau von 1,78 neuen Infektionen pro 1000 Menschen und Tag.
- [Bild 2](figure/fixed-protection.png), links: rund 10 Tage ansteckend, danach 13 Tage immun (genauer: Schutz 2,314-mal so lang wie die ansteckende Zeit, R0 = 3,371). Etwa alle 33 Tage kommt dieselbe Welle, empfänglich sind zwischen 21 und 41 %. Mit gewöhnlichem Schutz sind es am Start 57 % und später 30 %.
- Wie weit „R0 knapp über 1“ reicht: bei Gammaverteilungen mit 58 % Schwankung bis etwa 1,31, mit 67 % nur bis etwa 1,03.
- Bei anderen Werten kann sich die Infektion auch bei fester Schutzdauer einpendeln. In einer Simulation war das so, wenn der Schutz 2,2-mal so lang war wie die ansteckende Zeit und R0 = 3.

**Was andere schon hatten.** Für das gewöhnliche Modell mit einer Bevölkerung ist das Einpendeln lange bekannt. Für allgemeinere Ansteckungsverläufe haben wir Beweise gefunden, die Bedingungen an die Raten brauchen. **Huo, Yang und Xiang (2019) könnten unseren Satz für eine Bevölkerung ganz oder teilweise schon enthalten.** Wir kennen nur den Abstract, und das steht offen im Text. Dasselbe gilt für Peng und Yang (2020) und Muroya, Kuniya und Enatsu (2015). Dass es bei fester Schutzdauer Wellen gibt, ist seit Anfang der 1980er Jahre bekannt, und die Formel für die Welle kommt aus einem anderen Fach (Volterra-Gitter). Vorsicht oder Sättigung haben Enatsu, Nakata und Muroya 2012 in einem ähnlichen Modell behandelt, mit einer Bedingung an die Raten. Zu Gammaverteilungen haben Gonçalves, Abramson und Gomes 2011 gerechnet. Ob eine ältere Arbeit zur Stabilität bei Verzögerungen (Anderson 1993) die 48 % schon enthält, wissen wir nicht, wir haben sie nicht gelesen. Dass unsere Ergebnisse neu sind, behaupten wir nirgends.

**Dein Anteil im Text**, wie bisher: Du hast das Projekt gestartet, Ziele festgelegt und entscheidest über die Veröffentlichung. Keine Beweisidee kam von dir. Die Hauptarbeit hat das KI-Modell gemacht. Verfasser und Prüfer sind dasselbe KI-Modell in getrennten Sitzungen.

**Bild und Erklärung** in Alltagssprache gehören dazu, im Eintrag auf Englisch: [`EXPLAINER.md`](EXPLAINER.md).

---

## Titel

**Englisch (Vorschlag):** When does an infection with waning immunity settle? The role of variation in the time of protection

**Deutsch:** Wann pendelt sich eine Infektion mit nachlassender Immunität ein? Welche Rolle die Schwankung der Schutzdauer spielt

## Abstract, englisch (Vorschlag)

People catch an infection, recover, are protected for a while and can catch it again. Does such an infection settle at a fixed level, or can it come back in waves forever? In the models here much depends on how much the time of protection varies from person to person.

We prove in Lean 4:

1. Ordinary protection: it always settles. As in the ordinary SIRS model, a person passes through two phases after an infection, each ending at a constant rate, and is then fully susceptible again. Infectiousness may depend on the time since infection in any way, with a latent period, peaks or jumps; it only has to be bounded and to end with the person's protection at the latest. The population is closed, or everybody dies at the same rate and is replaced by a susceptible newborn. Every start has exactly one solution. If R0 > 1, there is exactly one equilibrium with infection, and every solution tends to it if those infected at the start can still infect others.

2. Networks. The same holds for finitely many cities with different rates if the infection can get from every city to every other, perhaps through others.

3. Protection of fixed length: it need not settle. If everybody is infectious for exactly the same time and then immune for exactly the same time, there are examples in which the same wave repeats itself forever. In one of them protection, counted from the infection, lasts 2.2 to 2.4 times as long as the infectious period, and R0 is between 3.2 and 3.6. Replace the fixed time of protection by that of 1, with the same mean, the same mean infectiousness at every time since infection and the same past infections, and the infection settles.

4. Little variation. If the standard deviation of the time of protection is at most 48.34% of its mean, whatever the distribution, then for every R0 close enough to 1 there is some course of infectiousness, constructed to fit, with a wave that never ends. For gamma distributions this holds below 71% (shape above 2). Nothing is said about larger R0.

5. Caution at high case numbers. 1 and 2 remain true if people become more careful when there are many cases, or if infection saturates: the rate of infection may grow more slowly than the number of infectious people. This caution acts without delay and is never so strong that more infectious people infect fewer.

What this means: with ordinary protection neither the timing of infectiousness nor such caution can keep waves going forever in these models. The mean time of protection is not enough to tell whether an infection settles. What does not follow: anything about a real disease. We do not say how long settling takes, whether the waves are stable or for which values they occur. Seasons, chance, new variants, deaths from the disease, gradual loss of protection, caution with a delay and movement between cities are left out, as are models in which recovery begins only after the latent period (SEIRS).

Known before: waves with protection of fixed length since the early 1980s (Hethcote, Stech and van den Driessche 1981; Diekmann and Montijn 1982), the formula used for the wave in 3 from the Volterra lattice, and numerical results on gamma distributions (Gonçalves, Abramson and Gomes 2011). Convergence as in 1 was proved under conditions on the rates (Chen, Yang and Zhang 2014; Enatsu, Nakata and Muroya 2012, also with saturation). Three papers are known to us only through abstracts or reviews. According to its abstract, Huo, Yang and Xiang (2019) prove global stability for R0 > 1 in an SIRS model with infection age and relapse on a scale-free network; this may contain 1, wholly or in part. Peng and Yang (2020) and Muroya, Kuniya and Enatsu (2015) treat related models with delay and more general laws of infection, and may contain parts of 1, 2 or 5. We do not claim that our results were unknown.

An AI model wrote statements, proofs and texts. Lean accepts the proofs without sorry, with standard axioms only. Other sessions of the same AI model reviewed them. No mathematician has checked them, this text, or whether both agree.

## Abstract, deutsch (nur zum Lesen)

Menschen stecken sich an, werden gesund, sind eine Weile geschützt und können sich erneut anstecken. Pendelt sich so eine Infektion auf einem festen Niveau ein, oder kann sie für immer in Wellen wiederkommen? In den Modellen hier hängt viel davon ab, wie stark die Schutzdauer von Mensch zu Mensch schwankt.

Wir beweisen in Lean 4:

1. Gewöhnlicher Schutz: Sie pendelt sich immer ein. Wie im gewöhnlichen SIRS-Modell durchläuft ein Mensch nach der Ansteckung zwei Phasen, die jeweils mit konstanter Rate enden, und ist danach wieder voll empfänglich. Die Ansteckungsfähigkeit darf beliebig von der Zeit seit der Ansteckung abhängen, mit Latenzzeit, Spitzen oder Sprüngen; sie muss nur beschränkt sein und spätestens mit dem Schutz des Menschen enden. Die Bevölkerung ist geschlossen, oder alle sterben mit derselben Rate und werden durch empfängliche Neugeborene ersetzt. Zu jedem Start gibt es genau eine Lösung. Ist R0 > 1, gibt es genau ein Gleichgewicht mit Infektion, und jede Lösung läuft dorthin, wenn die am Anfang Infizierten noch andere anstecken können.

2. Netze. Dasselbe gilt für endlich viele Städte mit verschiedenen Raten, wenn die Infektion von jeder Stadt in jede andere gelangen kann, vielleicht über weitere.

3. Feste Schutzdauer: Sie muss sich nicht einpendeln. Sind alle genau gleich lang ansteckend und danach genau gleich lang immun, gibt es Beispiele, in denen sich dieselbe Welle für immer wiederholt. In einem davon dauert der Schutz, gezählt ab der Ansteckung, 2,2- bis 2,4-mal so lange wie die ansteckende Zeit, und R0 liegt zwischen 3,2 und 3,6. Ersetzt man die feste Schutzdauer durch die aus 1, mit demselben Mittel, demselben mittleren Ansteckungsverlauf und denselben früheren Ansteckungen, pendelt sich die Infektion ein.

4. Wenig Schwankung. Beträgt die Standardabweichung der Schutzdauer höchstens 48,34 % ihres Mittelwerts, egal bei welcher Verteilung, dann gibt es für jedes R0 nahe genug bei 1 einen passend gebauten Verlauf der Ansteckungsfähigkeit mit einer Welle, die nie endet. Bei Gammaverteilungen gilt das unter 71 % (Form über 2). Über größere R0 wird nichts gesagt.

5. Vorsicht bei hohen Fallzahlen. 1 und 2 gelten weiter, wenn Menschen bei vielen Fällen vorsichtiger werden oder die Ansteckung sich sättigt: Die Ansteckungsrate darf langsamer wachsen als die Zahl der Ansteckenden. Diese Vorsicht wirkt ohne Verzögerung und ist nie so stark, dass mehr Ansteckende weniger Menschen anstecken.

Was das heißt: Bei gewöhnlichem Schutz können in diesen Modellen weder der Zeitpunkt, zu dem jemand ansteckend ist, noch solche Vorsicht Wellen für immer in Gang halten. Die mittlere Schutzdauer reicht nicht aus, um zu sagen, ob sich eine Infektion einpendelt. Was nicht folgt: irgendetwas über eine echte Krankheit. Wir sagen nicht, wie lange das Einpendeln dauert, ob die Wellen stabil sind oder für welche Werte es sie gibt. Jahreszeiten, Zufall, neue Varianten, Tod durch die Krankheit, allmählicher Verlust des Schutzes, Vorsicht mit Verzögerung und Reisen zwischen Städten fehlen, ebenso Modelle, in denen die Genesung erst nach der Latenzzeit beginnt (SEIRS).

Vorher bekannt: Wellen bei fester Schutzdauer seit Anfang der 1980er Jahre (Hethcote, Stech und van den Driessche 1981; Diekmann und Montijn 1982), die Formel für die Welle in 3 aus dem Volterra-Gitter und numerische Ergebnisse zu Gammaverteilungen (Gonçalves, Abramson und Gomes 2011). Einpendeln wie in 1 wurde unter Bedingungen an die Raten bewiesen (Chen, Yang und Zhang 2014; Enatsu, Nakata und Muroya 2012, auch mit Sättigung). Drei Arbeiten kennen wir nur aus Abstracts oder Referaten. Laut Abstract beweisen Huo, Yang und Xiang (2019) globale Stabilität für R0 > 1 in einem SIRS-Modell mit Infektionsalter und Rückfall auf einem skalenfreien Netz; das könnte 1 ganz oder teilweise enthalten. Peng und Yang (2020) sowie Muroya, Kuniya und Enatsu (2015) behandeln verwandte Modelle mit Verzögerung und allgemeineren Ansteckungsgesetzen und könnten Teile von 1, 2 oder 5 enthalten. Wir behaupten nicht, dass unsere Ergebnisse unbekannt waren.

Ein KI-Modell hat Aussagen, Beweise und Texte geschrieben. Lean nimmt die Beweise ohne sorry an (also ohne Lücke), nur mit den üblichen Axiomen. Andere Sitzungen desselben KI-Modells haben sie geprüft. Kein Mathematiker hat sie geprüft, auch nicht diesen Text oder ob beides übereinstimmt.
