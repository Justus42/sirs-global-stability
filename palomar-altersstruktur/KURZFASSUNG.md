# Eintrag zur Altersstruktur: Lesefassung für Justus

Entwurf, 27.12.2026, Claude Opus 5.6 (KI). Nichts eingereicht. Kein Mathematiker hat Beweise oder Text gelesen. Den Stand vom 26.12. haben eine andere Sitzung desselben KI-Modells und Gemini 4 Helium über Antigravity gegengelesen, dort ohne Lean und die Beweise nur in Teilen. **Neu ist Punkt 4** (lange Immunität). Ihn hat bisher nur dieselbe andere Sitzung gelesen, kein Modell einer anderen Familie, und im Abstract ist er noch nicht freigegeben. Sonst ist der Abstract Wort für Wort der freigegebene.

**Die Frage.** Manche Infektionen kann man immer wieder bekommen, weil der Schutz nachlässt. Pendelt sich so eine Infektion immer auf demselben Niveau ein, egal wie sie angefangen hat, auch wenn Empfänglichkeit, Ansteckungskraft, Krankheitsdauer und Schutz vom Alter abhängen? Eine Arbeit von 2019 (Okuwa, Inaba, Kuniya) ließ offen, ob es nur ein Niveau gibt.

**Was in Lean bewiesen ist** (Lean ist ein Programm, das Beweise Schritt für Schritt prüft). Es gilt das Modell dieser Arbeit mit „trennbaren“ Kontakten: Wie leicht einer den anderen ansteckt, ist die Empfänglichkeit des einen mal die Ansteckungskraft des anderen.

1. **Kurzer Schutz, ein Niveau.** Hält der Schutz in jedem Alter im Mittel höchstens doppelt so lange wie die Infektion und ist R0 über 1, gibt es genau ein Niveau, und jeder Verlauf läuft dorthin, bei dem am Anfang die Gesamtzahl der Infizierten über null liegt. „In jedem Alter“ meint: so lange, wie beides dauern würde, wenn die Raten dieses Alters gleich blieben. Fast jedes Alter genügt.
2. **Die Grenze 2.** Entscheidend ist, wie oft die mittlere Dauer des Schutzes in ein Leben passt. Die 2 ist scharf, lässt sich also nicht vergrößern, wenn das beliebig oft sein darf: Zu jedem Faktor darüber gibt es dann ein Beispiel mit mindestens drei Niveaus. Ist die Zahl begrenzt, kann die Grenze höher liegen, das ist offen.
3. **Zwei stabile Niveaus.** In einem Beispiel gibt es zwei stabile Niveaus, dazwischen ein drittes. Wer nahe genug an einem der beiden stabilen startet, läuft dorthin.
4. **Kurze Infektion, langer Schutz: höchstens ein niedriges Niveau.** Dauert die Infektion in jedem Alter im Mittel höchstens 14 Tage und der Schutz mindestens ein halbes Jahr, gibt es höchstens ein Niveau, bei dem sich Empfängliche in jedem Alter höchstens 13-mal im Jahr anstecken würden. Ist außerdem R0 über 1 und die Übertragung schwach, gibt es genau eines. Schwach heißt: Man denke sich eine Bevölkerung ohne Schutz, in der alle so empfänglich sind wie die empfänglichste Altersgruppe und die Infektion in jedem Alter so lange dauert wie die längste. Dort steckt ein Infizierter im Durchschnitt höchstens etwa 1,5 andere an. „R0 höchstens 1,5“ allein genügt nach unserer Handrechnung nicht. Gemeint sind wie in Punkt 1 die Raten jedes Alters, fast jedes Alter genügt.

**Was nur gerechnet oder von Hand gefolgert ist.** Gerechnet sind die Kurven im Bild und die Zahlen: Von 1 von 100 Infizierten geht es auf 4 von 100, von 20 auf 74, umgeschlagen ist es bei knapp 3. Ebenso, dass die Grenze höher liegt, wenn ein Leben nur wenige Schutzdauern umfasst. Von Hand folgt: Die 2 ist auch bei fester Lebensspanne scharf, solange der Schutz beliebig kurz sein darf.

**Was man daraus nicht schließen darf.** Die Raten der Beispiele sind künstlich, für echte Krankheiten oder Maßnahmen folgt nichts. Auf Atemwegsinfekte passt Punkt 1 nicht, dort hält der Schutz meist viel länger. Punkt 4 ist für solche Dauern gedacht, aber 14 Tage und ein halbes Jahr sind Annahmen für jedes Alter, keine Messwerte. Niveaus mit mehr Ansteckungen schließt er nicht aus, und ob sich die Infektion einpendelt, sagt er nicht.

**Was andere schon hatten.** Dass es bei R0 über 1 mindestens ein Niveau gibt und sonst keines, stand schon in der Arbeit von 2019. El-Doma nannte die Eindeutigkeit 2006 ein offenes Problem. Hethcote bemerkte 2000 ohne Beispiel, dass ein Niveau bei ungewöhnlichen Kontakten instabil sein könnte. Khan und Zaman melden 2018 genau ein Niveau. Von dieser Arbeit und von Gupur und Li 2004 kennen wir nur die Zusammenfassung, das steht offen im Text. Zu Punkt 4: Dass es ganz nahe bei null nur ein Niveau gibt, lässt sich schon aus einem Beweis der Arbeit von 2019 ablesen. Eine ausdrückliche Grenze wie hier haben wir bei begrenzter Suche nicht gefunden. Dass unsere Ergebnisse neu sind, behaupten wir nicht.

**Dein Anteil im Text**, wie bisher: Du hast das Projekt gestartet, Ziele festgelegt und entscheidest über die Veröffentlichung. Keine Beweisidee kam von dir. Die Hauptarbeit hat das KI-Modell gemacht.

**Bild und Erklärung** in Alltagssprache gehören dazu, im Eintrag auf Englisch: [`EXPLAINER.md`](https://github.com/Justus42/sirs-global-stability/blob/main/palomar-altersstruktur/EXPLAINER.md). Die deutsche Fassung ist die [`ERKLAERUNG.md`](https://github.com/Justus42/sirs-global-stability/blob/main/verallgemeinerung/altersstruktur-erklaerung/ERKLAERUNG.md).

---

## Titel

**Englisch (dieser Wortlaut wird eingereicht):** One or several endemic equilibria in an age-structured SIRS epidemic model with separable mixing

**Deutsch:** Ein oder mehrere Gleichgewichte mit Infektion in einem SIRS-Epidemiemodell mit Altersstruktur und trennbaren Kontakten

## Abstract, englisch (dieser Wortlaut wird eingereicht)

People catch an infection, recover, are immune for a while and can catch it again. How easily they are infected, how strongly they infect others, how fast they recover and how fast immunity is lost depend on age. Does the infection always settle at the same level, however it began? Okuwa, Inaba and Kuniya (2019) left open whether the equilibrium with infection is unique in such a model, even for separable mixing. El-Doma (2006) had called this an open problem in a broader model.

We prove in Lean 4, for the model of 2019 under its assumptions and with separable mixing (infection rate = susceptibility of one person times infectiousness of the other):

1. Short immunity, one level. Suppose that at almost every age the recovery rate is at most twice the rate at which immunity is lost; if a person kept the rates of that age, immunity would then last on average at most twice as long as the infection. If R0 > 1, there is exactly one equilibrium with infection, and from every start with a positive total number of infected people the solution tends to it, uniformly in age. If R0 <= 1, there is none.

2. The factor 2. For every factor above 2 there are rates with R0 > 1 and at least three equilibria with infection. What matters is how many mean durations of immunity fit into the maximal life span. The factor 2 is sharp if this number may be arbitrarily large. If it is bounded, the limit may be higher; this is not settled here.

3. Two stable levels. For one choice of rates (R0 about 14.5), two equilibria with infection are both stable, and from every start close enough to one of them the solution tends to it. A third equilibrium lies between them. So the level that is reached can depend on the start.

4. Long immunity, at most one low level. Suppose that at almost every age, if a person kept the rates of that age, the infection would last on average at most 14 days and immunity at least half a year. Then there is at most one equilibrium with infection at which, at almost every age, susceptible people are infected at a rate of at most 13 per year. Equilibria above this bound are not excluded, and nothing is stated about whether the infection settles at such a level.

The rates in 2 and 3 are artificial. Nothing follows for real diseases or measures against them. In respiratory infections immunity usually lasts much longer than 1 allows.

Known before: existence for R0 > 1, no equilibrium with infection for R0 <= 1, and exactly one solution for every start (Okuwa et al.). Several equilibria were known in related models, and Hethcote (2000) remarked, without an example, that with age groups the equilibrium could be unstable for unusual contact rates. Khan and Zaman (2018) report a unique equilibrium with infection for an age-structured SIRS model. Of that paper and of Gupur and Li (2004), on such a model with vaccination, we know only the abstracts and cannot say how they relate to our results. We did not check proofs of others. Our limited searches until 26 December 2026 do not show whether the results above were known.

An AI model wrote statements, proofs and texts. Lean accepts the proofs without sorry, with standard axioms only. No mathematician has checked them, this text, or whether both agree.

## Abstract, deutsche Übersetzung

Menschen stecken sich an, werden gesund, sind eine Weile immun und können sich erneut anstecken. Wie leicht sie sich anstecken, wie stark sie andere anstecken, wie schnell sie gesund werden und wie schnell die Immunität verloren geht, hängt vom Alter ab. Pendelt sich die Infektion immer auf demselben Niveau ein, egal wie sie angefangen hat? Okuwa, Inaba und Kuniya (2019) ließen offen, ob das Gleichgewicht mit Infektion in einem solchen Modell eindeutig ist, selbst bei trennbaren Kontakten. El-Doma (2006) hatte das in einem allgemeineren Modell ein offenes Problem genannt.

Wir beweisen in Lean 4, für das Modell von 2019 unter dessen Annahmen und mit trennbaren Kontakten (Ansteckungsrate = Empfänglichkeit der einen Person mal Ansteckungskraft der anderen):

1. Kurze Immunität, ein Niveau. In fast jedem Alter sei die Genesungsrate höchstens doppelt so groß wie die Rate, mit der die Immunität verloren geht. Behielte ein Mensch die Raten dieses Alters, hielte die Immunität dann im Mittel höchstens doppelt so lange wie die Infektion. Ist R0 > 1, gibt es genau ein Gleichgewicht mit Infektion, und von jedem Start mit einer positiven Gesamtzahl von Infizierten läuft die Lösung dorthin, gleichmäßig in allen Altern. Ist R0 <= 1, gibt es keines.

2. Der Faktor 2. Zu jedem Faktor über 2 gibt es Raten mit R0 > 1 und mindestens drei Gleichgewichten mit Infektion. Entscheidend ist, wie oft die mittlere Dauer der Immunität in die maximale Lebensspanne passt. Der Faktor 2 ist scharf, wenn diese Zahl beliebig groß sein darf. Ist sie beschränkt, kann die Grenze höher liegen; das ist hier nicht geklärt.

3. Zwei stabile Niveaus. Für eine bestimmte Wahl der Raten (R0 etwa 14,5) sind zwei Gleichgewichte mit Infektion beide stabil, und von jedem Start, der nahe genug an einem von ihnen liegt, läuft die Lösung dorthin. Ein drittes Gleichgewicht liegt dazwischen. Das erreichte Niveau kann also vom Start abhängen.

4. Lange Immunität, höchstens ein niedriges Niveau. In fast jedem Alter gelte: Behielte ein Mensch die Raten dieses Alters, dauerte die Infektion im Mittel höchstens 14 Tage und die Immunität mindestens ein halbes Jahr. Dann gibt es höchstens ein Gleichgewicht mit Infektion, bei dem sich Empfängliche in fast jedem Alter mit einer Rate von höchstens 13 pro Jahr anstecken. Gleichgewichte über dieser Grenze sind nicht ausgeschlossen, und ob sich die Infektion auf ein solches Niveau einpendelt, wird nicht gesagt.

Die Raten in 2 und 3 sind künstlich. Für echte Krankheiten oder Maßnahmen dagegen folgt nichts. Bei Atemwegsinfekten hält die Immunität meist viel länger, als 1 erlaubt.

Vorher bekannt: dass es bei R0 > 1 ein Gleichgewicht mit Infektion gibt und bei R0 <= 1 keines, und dass es zu jedem Start genau eine Lösung gibt (Okuwa u. a.). Mehrere Gleichgewichte kannte man aus verwandten Modellen, und Hethcote (2000) bemerkte ohne Beispiel, dass das Gleichgewicht mit Altersgruppen bei ungewöhnlichen Kontaktraten instabil sein könnte. Khan und Zaman (2018) melden ein eindeutiges Gleichgewicht mit Infektion für ein SIRS-Modell mit Altersstruktur. Von dieser Arbeit und von Gupur und Li (2004), zu einem solchen Modell mit Impfung, kennen wir nur die Zusammenfassungen und können nicht sagen, wie sie sich zu unseren Ergebnissen verhalten. Beweise anderer haben wir nicht geprüft. Unsere begrenzten Suchen bis zum 26. Dezember 2026 zeigen nicht, ob die Ergebnisse oben bekannt waren.

Ein KI-Modell hat Aussagen, Beweise und Texte geschrieben. Lean nimmt die Beweise ohne sorry an (also ohne Lücke), nur mit den üblichen Axiomen. Kein Mathematiker hat sie geprüft, auch nicht diesen Text oder ob beides übereinstimmt.

---

## Zur Wahl: Punkt 4 im Abstract

Oben steht **Fassung A**, nur „höchstens ein Niveau“. **Fassung B** nennt zusätzlich „genau eines bei schwacher Übertragung“. Alles andere ist in beiden gleich. Es entscheidet Justus.

**Fassung B, englisch:**

4. Long immunity, at most one low level. Suppose that at almost every age, if a person kept the rates of that age, the infection would last on average at most 14 days and immunity at least half a year. Then there is at most one equilibrium with infection at which, at almost every age, susceptible people are infected at a rate of at most 13 per year. If moreover R0 > 1 and transmission is so weak that this rate would be at most 1.5 times the lowest recovery rate even if everyone were infected, there is exactly one equilibrium with infection. Without this condition, equilibria above the bound of 13 per year are not excluded. In both cases, nothing is stated about whether the infection settles at such a level.

**Fassung B, deutsch:**

4. Lange Immunität, höchstens ein niedriges Niveau. In fast jedem Alter gelte: Behielte ein Mensch die Raten dieses Alters, dauerte die Infektion im Mittel höchstens 14 Tage und die Immunität mindestens ein halbes Jahr. Dann gibt es höchstens ein Gleichgewicht mit Infektion, bei dem sich Empfängliche in fast jedem Alter mit einer Rate von höchstens 13 pro Jahr anstecken. Ist außerdem R0 > 1 und die Übertragung so schwach, dass diese Rate selbst dann höchstens das 1,5-Fache der kleinsten Genesungsrate wäre, wenn alle infiziert wären, gibt es genau ein Gleichgewicht mit Infektion. Ohne diese Bedingung sind Gleichgewichte über der Grenze von 13 pro Jahr nicht ausgeschlossen. In beiden Fällen wird nicht gesagt, ob sich die Infektion auf ein solches Niveau einpendelt.

**Vorschlag: A.** Sie ist kürzer, und die Bedingung in B versteht man nur mit Mühe. In Lean, in den Metadaten und in `EXPLAINER.md` steht der Zusatz bei beiden Fassungen.
