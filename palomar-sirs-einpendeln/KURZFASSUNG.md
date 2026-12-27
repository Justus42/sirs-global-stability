# Eintrag 4 (SIRS, nachlassende Immunität): Lesefassung für Justus

Entwurf, 27.12.2026, Claude Opus 5.6 (KI). Nichts eingereicht. Titel und Abstract warten auf deine Freigabe. Kein Mathematiker hat Beweise oder Text gelesen, und diesen Eintrag hat noch keine andere Sitzung gegengelesen.

**Die Frage.** Manche Infektionen kann man immer wieder bekommen, weil der Schutz nachlässt. Oft kommen sie erst in Wellen. Klingen die Wellen ab, bis die Infektion auf einem festen Niveau bleibt? Oder können sie für immer weitergehen, auch ohne Jahreszeiten und neue Varianten?

**Die Antwort im Modell.** Ist R0 über 1, pendelt sie sich immer ein, und zwar auf genau einem Niveau. Es ist egal, wann jemand ansteckend ist: früh, spät oder in mehreren Schüben. Es ist auch egal, wie lange Infektion und Schutz im Mittel dauern.

**Was in Lean bewiesen ist** (Lean ist ein Programm, das Beweise Schritt für Schritt prüft):

1. **Eine Bevölkerung.** Zu jedem Start gibt es genau einen Verlauf. Bei R0 über 1 gibt es genau ein Niveau mit Infektion, und jeder Verlauf läuft dorthin, wenn die am Anfang Infizierten noch jemanden anstecken können.
2. **Netze aus Städten.** Dasselbe gilt, wenn die Infektion von jeder Stadt in jede andere gelangen kann, vielleicht über weitere. Jede Stadt darf eigene Raten haben.

**Welcher Schutz gemeint ist.** Nach der Ansteckung kommen zwei Phasen, die jeweils mit konstanter Rate enden, also verschieden lange dauern. Danach ist man wieder voll empfänglich. Das ist der Schutz des gewöhnlichen SIRS-Modells. Ansteckend kann man in beiden Phasen sein.

> **Lücke, zweiter Teil:** Hier soll ein Gegenbeispiel bei fester Schutzdauer stehen, sobald es in Lean bewiesen und geprüft ist. Bis dahin steht im Eintrag dazu nur, was andere gezeigt haben: Werden alle nach genau derselben Zeit wieder empfänglich, kann das Niveau instabil sein (Diekmann und Montijn 1982). Auch ein weiterer Satz hätte hier Platz, wenn du dich dafür entscheidest.

**Was man daraus schließen darf.** Hören Wellen in einem solchen Modell nie auf, reicht der Zeitpunkt, zu dem jemand ansteckend ist, als Erklärung nicht aus. Es muss etwas dazukommen, das hier fehlt, etwa Jahreszeiten, neue Varianten oder eine andere Art von Schutz.

**Was man nicht schließen darf.** Für echte Krankheiten folgt nichts, dort lässt der Schutz meist allmählich nach. Wellen auf dem Weg sind möglich, und wie lange es dauert, sagen die Sätze nicht. Nicht enthalten sind auch Modelle, in denen die Genesung erst nach der Latenzzeit beginnt (SEIRS), Tod durch die Krankheit, Zufall und Reisen zwischen Städten.

**Nur gerechnet, nicht bewiesen** sind die Kurven im [Bild](figure/three-courses.png): Drei verschiedene Zeitverläufe der Ansteckungsfähigkeit bei R0 = 3 enden auf demselben Niveau von 1,78 neuen Infektionen pro 1000 Menschen und Tag.

**Was andere schon hatten.** Für das gewöhnliche Modell mit einer Bevölkerung ist das Einpendeln lange bekannt. Für allgemeinere Ansteckungsverläufe haben wir Beweise gefunden, die Bedingungen an die Raten brauchen. **Huo, Yang und Xiang (2019) könnten unseren Satz für eine Bevölkerung ganz oder teilweise schon enthalten.** Wir kennen nur den Abstract, und das steht offen im Text. Dasselbe gilt für Peng und Yang (2020) und Muroya, Kuniya und Enatsu (2015). Dass unsere Ergebnisse neu sind, behaupten wir nirgends.

**Dein Anteil im Text**, wie bisher: Du hast das Projekt gestartet, Ziele festgelegt und entscheidest über die Veröffentlichung. Keine Beweisidee kam von dir. Die Hauptarbeit hat das KI-Modell gemacht. Verfasser und Prüfer sind dasselbe KI-Modell in getrennten Sitzungen.

**Bild und Erklärung** in Alltagssprache gehören dazu, im Eintrag auf Englisch: [`EXPLAINER.md`](EXPLAINER.md).

---

## Titel

**Englisch (Vorschlag):** When does an infection with waning immunity settle? SIRS models with arbitrary infectivity, for one population and for networks

**Deutsch:** Wann pendelt sich eine Infektion mit nachlassender Immunität ein? SIRS-Modelle mit beliebigem Verlauf der Ansteckungsfähigkeit, für eine Bevölkerung und für Netze

## Abstract, englisch (Vorschlag)

People catch an infection, recover, are protected for a while and can catch it again. Does such an infection settle at a fixed level, or can it come back in waves forever? In the SIRS models of this entry it always settles if R0 > 1, whatever the timing of infectiousness.

Protection is that of the ordinary SIRS model: after an infection a person passes through two phases, each ending at a constant rate, and is then fully susceptible again. In the ordinary model these are the infectious and the immune phase. Here infectiousness may depend on the time since infection in any way, with a latent period, peaks or jumps. It only has to be bounded and to end with the person's protection at the latest. The population is closed, or everybody dies at the same rate and is replaced by a susceptible newborn.

We prove in Lean 4:

1. One population. Every start has exactly one solution. If R0 > 1, there is exactly one equilibrium with infection, and every solution tends to it if those infected at the start can still infect others.

2. Networks. The same holds for finitely many cities if the infection can get from every city to every other, perhaps through others. Every city has its own rates, and every pair of cities its own timing of infectiousness. R0 is the spectral radius of the next-generation matrix.

There is no further condition on how long infection and protection last.

What this means: in these models the timing of infectiousness alone cannot keep waves going forever. Waves on the way are possible, and we do not say how long they last. What does not follow: anything about a real disease. Seasons, chance, new variants, deaths from the disease, gradual loss of protection and movement between cities are left out, as are models in which recovery begins only after the latent period (SEIRS). The kind of protection matters: if everybody becomes susceptible again after exactly the same time, the equilibrium can be unstable (Diekmann and Montijn 1982).

Known before: that the ordinary model settles, for one population. With births and deaths, convergence was also proved, under conditions on the rates, by Chen, Yang and Zhang (2014) for infectiousness depending on the time since infection, and by Enatsu, Nakata and Muroya (2012) and Muroya, Enatsu and Nakata (2011) for distributed delays. Three papers are known to us only through abstracts or reviews. According to its abstract, Huo, Yang and Xiang (2019) prove global stability for R0 > 1 in an SIRS model with infection age and relapse on a scale-free network; this may contain our theorem for one population, wholly or in part. Peng and Yang (2020) and Muroya, Kuniya and Enatsu (2015) treat related models with delay. We cannot say whether they cover our results or special cases, and we do not claim that our results were unknown.

An AI model wrote statements, proofs and texts. Lean accepts the proofs without sorry, with standard axioms only. Other sessions of the same AI model reviewed them. No mathematician has checked them, this text, or whether both agree.

## Abstract, deutsch (nur zum Lesen)

Menschen stecken sich an, werden gesund, sind eine Weile geschützt und können sich erneut anstecken. Pendelt sich so eine Infektion auf einem festen Niveau ein, oder kann sie für immer in Wellen wiederkommen? In den SIRS-Modellen dieses Eintrags pendelt sie sich bei R0 > 1 immer ein, egal wann nach der Ansteckung jemand ansteckend ist.

Der Schutz ist der des gewöhnlichen SIRS-Modells: Nach einer Ansteckung durchläuft ein Mensch zwei Phasen, die jeweils mit konstanter Rate enden, und ist danach wieder voll empfänglich. Im gewöhnlichen Modell sind das die ansteckende und die immune Phase. Hier darf die Ansteckungsfähigkeit beliebig von der Zeit seit der Ansteckung abhängen, mit Latenzzeit, Spitzen oder Sprüngen. Sie muss nur beschränkt sein und spätestens mit dem Schutz des Menschen enden. Die Bevölkerung ist geschlossen, oder alle sterben mit derselben Rate und werden durch empfängliche Neugeborene ersetzt.

Wir beweisen in Lean 4:

1. Eine Bevölkerung. Zu jedem Start gibt es genau eine Lösung. Ist R0 > 1, gibt es genau ein Gleichgewicht mit Infektion, und jede Lösung läuft dorthin, wenn die am Anfang Infizierten noch andere anstecken können.

2. Netze. Dasselbe gilt für endlich viele Städte, wenn die Infektion von jeder Stadt in jede andere gelangen kann, vielleicht über weitere. Jede Stadt hat ihre eigenen Raten, und für jedes Paar von Städten darf die Ansteckungsfähigkeit anders verlaufen. R0 ist der Spektralradius der Matrix der nächsten Generation.

Eine weitere Bedingung an die Dauer von Infektion und Schutz gibt es nicht.

Was das heißt: In diesen Modellen kann allein der Zeitpunkt, zu dem jemand ansteckend ist, Wellen nicht für immer in Gang halten. Wellen auf dem Weg sind möglich, und wie lange sie dauern, sagen wir nicht. Was nicht folgt: irgendetwas über eine echte Krankheit. Jahreszeiten, Zufall, neue Varianten, Tod durch die Krankheit, allmählicher Verlust des Schutzes und Reisen zwischen Städten fehlen, ebenso Modelle, in denen die Genesung erst nach der Latenzzeit beginnt (SEIRS). Die Art des Schutzes zählt: Werden alle nach genau derselben Zeit wieder empfänglich, kann das Gleichgewicht instabil sein (Diekmann und Montijn 1982).

Vorher bekannt: Dass sich das gewöhnliche Modell für eine Bevölkerung einpendelt. Mit Geburten und Todesfällen ist das Einpendeln, unter Bedingungen an die Raten, auch bewiesen von Chen, Yang und Zhang (2014) für Ansteckungsfähigkeit, die von der Zeit seit der Ansteckung abhängt, und von Enatsu, Nakata und Muroya (2012) und Muroya, Enatsu und Nakata (2011) für verteilte Verzögerungen. Drei Arbeiten kennen wir nur aus Abstracts oder Referaten. Laut Abstract beweisen Huo, Yang und Xiang (2019) globale Stabilität für R0 > 1 in einem SIRS-Modell mit Infektionsalter und Rückfall auf einem skalenfreien Netz; das könnte unseren Satz für eine Bevölkerung ganz oder teilweise enthalten. Peng und Yang (2020) sowie Muroya, Kuniya und Enatsu (2015) behandeln verwandte Modelle mit Verzögerung. Wir können nicht sagen, ob sie unsere Ergebnisse oder Sonderfälle abdecken, und behaupten nicht, dass unsere Ergebnisse unbekannt waren.

Ein KI-Modell hat Aussagen, Beweise und Texte geschrieben. Lean nimmt die Beweise ohne sorry an (also ohne Lücke), nur mit den üblichen Axiomen. Andere Sitzungen desselben KI-Modells haben sie geprüft. Kein Mathematiker hat sie geprüft, auch nicht diesen Text oder ob beides übereinstimmt.
