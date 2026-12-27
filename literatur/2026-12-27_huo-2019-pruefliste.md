# Prüfliste: Enthält Huo, Yang, Xiang 2019 schon unseren SIRS-Satz?

27.12.2026, Claude Opus 5.6 (KI). Der Volltext lag noch nicht vor. Die vier Kernfragen stammen von Justus, die Fragen 13 bis 17 gehen auf einen schriftlichen Nachtrag von Dot (KI) zurück, die übrigen Ergänzungen sind von mir. [E] = eigene Überlegung, ungeprüft.

**Arbeit:** Huo, Yang, Xiang, „Dynamics for an SIRS epidemic model with infection age and relapse on a scale-free network“, J. Franklin Inst. 356(13) (2019), 7411–7443, <https://doi.org/10.1016/j.jfranklin.2019.03.034>.
**Schlüsselstellen:** Modellgleichungen, Voraussetzungen, Theoreme 3.2.2 und 3.4.6. Die Nummern nennt Dot, wir haben sie nicht nachgesehen. Laut Abstract ist das endemische Gleichgewicht für R0 > 1 global asymptotisch stabil, ohne genannte Zusatzbedingung (Wortlaut in `2026-12-27_schutzverlauf-sirs-neuheit.md`, Abschnitt 8).
**Unsere Aussage zum Vergleich:** `lean/SIRS/InfectionAge/Statement.lean` in Pull Request 371 (Stand `9d7c0cc`), vor allem `Settling`, dort noch ohne Merge.

## Unsere Aussage in Kürze

Eine Bevölkerung, geschlossen (m = 0) oder mit gemeinsamer Sterberate m > 0 und empfänglichen Neugeborenen. Nach der Ansteckung folgen zwei Stufen des Schutzes mit Raten c und d, danach volle Empfänglichkeit. Der Ansteckungsverlauf λ(a) ist beliebig, nur beschränkt durch ein Vielfaches der Wahrscheinlichkeit, noch geschützt zu sein. Für jedes R0 > 1 und jeden zulässigen Start mit Infektion läuft alles ins endemische Gleichgewicht, **ohne Bedingung an c, d und m**.

„Unser Satz“ heißt in dieser Liste nur diese Lean-Aussage. Der Handbeweis in `verallgemeinerung/schutzverlauf-sirs/SATZ.md` (behauptet) gilt auch für andere Schutzdauern mit Bedingung (C) und für Netze mit beliebigen Kontakten. Das bliebe auch bei einem Treffer übrig.

## Kernfragen von Justus

| Nr. | Frage | Warum sie zählt |
|---|---|---|
| 1 | Hängen Ansteckung, Genesung und Rückfall jeweils vom Infektionsalter ab? | Bei uns ist die **Ansteckung** beliebig. Sind dort Ansteckung und Genesung beide konstant, bleibt nur das gewöhnliche SIRS übrig, und das ist ohnehin bekannt. Eine altersabhängige **Genesung** ginge über unseren Satz hinaus |
| 2 | Gibt es Geburten und Todesfälle? Darf die Sterberate null sein? Gibt es Krankheitstote? | Wir decken m = 0 und m > 0 ab. Verlangt ihr Beweis m > 0, bleibt die geschlossene Bevölkerung offen |
| 3 | Welche Bedingungen stehen in Theorem 3.4.6, auch versteckt in früheren Annahmen oder Lemmata? | Entscheidend ist jede Ungleichung zwischen den Raten, etwa wie δ < μ und μS\* > δR\* bei Chen, Yang, Zhang 2014 |
| 4 | Hält der Beweis bei langem Schutz, also Genesung viel schneller als Schutzverlust und Schutzverlust viel schneller als Tod? | Das ist der medizinisch wichtige Bereich, und dort greifen die Bedingungen der gelesenen Arbeiten meist nicht |

**Zu 4, wo man nachsieht:** In der Ableitung des Lyapunov-Funktionals entsteht aus dem Schutzverlust ein Term der Art δ(R − R\*)(1 − S\*/S). Er hat kein festes Vorzeichen [E]. Steht im Text, warum er unschädlich ist, oder wird er ohne Begründung weggelassen?

## Ergänzungen

| Nr. | Frage | Warum sie zählt |
|---|---|---|
| 5 | Was heißt „Rückfall“: von genesen zurück zu **ansteckend** oder zu **empfänglich**? Darf die Rückfallrate null sein? | Bei uns gibt es keinen Rückfall in die Ansteckung. Muss die Rate positiv sein, ist unser Fall nicht enthalten |
| 6 | Ist der Weg genesen zu empfänglich im Modell, mit **konstanter** Rate, und darf sie jeden positiven Wert haben? | Ohne ihn wäre es kein SIRS in unserem Sinn |
| 7 | Ist eine **einzige Gradklasse** erlaubt, oder verlangt das Modell mehrere Klassen oder eine bestimmte Gradverteilung? Benutzt der Beweis das? | Mit einer Klasse ist ihr Netz eine Bevölkerung. Es genügt auch, wenn die Ansteckungsrate nicht vom Grad abhängen muss: Dann verhalten sich alle Klassen gleich |
| 8 | Welche Ansteckungsverläufe sind erlaubt: beschränkt, stetig, gleichmäßig stetig, irgendwann überall positiv? Sind Latenz und Sprünge erlaubt? | Wir verlangen nur messbar und durch den Schutz beschränkt |
| 9 | Kann jemand noch anstecken, wenn die erste Stufe schon vorbei ist? | Bei uns ja, bis zum Ende des Schutzes. Siehe die Bemerkung unten |
| 10 | Für welche Starts gilt der Satz? Genügt irgendeine Infektion, oder muss sie noch ansteckungsfähig sein, und sind Genesene am Anfang erlaubt? | Wir verlangen nur, dass die Infizierten vom Anfang überhaupt noch anstecken können |
| 11 | Ist die Ansteckung proportional zu S mal Ansteckungskraft, und bleibt die Bevölkerung je Klasse gleich groß? | Sonst ist es ein anderes Modell |
| 12 | Global stabil in welchem Sinn: Einlaufen aller Verläufe oder auch lokale Stabilität? | Unsere Lean-Aussage behauptet nur das Einlaufen |

**Bemerkung zu 9 [E].** Auch wenn dort nur in der ersten Stufe angesteckt wird, kann fast unser ganzer Fall enthalten sein. Für die Ansteckungen zählt nur die gesamte Schutzdauer, und die ändert sich nicht, wenn man die beiden Stufen vertauscht. Nimmt man die langsamere Stufe als erste, so ist bei c ≠ d jeder unserer Ansteckungsverläufe von der Form β(a)·e^{−min(c,d)·a} mit beschränktem β. Eine Ansteckung nur in der ersten Stufe ist also allein kein Grund, Entwarnung zu geben. Auch die Starts passen, vom Gegenleser nachgerechnet: Für c > d wird aus (y₀, z₀) nach dem Tausch (y₀ + z₀(c−d)/c, z₀·d/c), die Summe und S bleiben gleich. Nur F₀ ist bei uns freier als bei einem Start aus Infizierten nach Infektionsalter.

## Zweiter Vergleich: die registrierten Einträge

Dot vergleicht Huo u. a. nicht mit dem Satz oben, sondern mit dem **Netz mit konstanten Raten**: endlich viele Gruppen, beliebige nichtnegative irreduzible Kontaktmatrix W, eigene Raten γᵢ, δᵢ > 0 je Gruppe, keine Geburten und Todesfälle, R0 > 1. Der Volltext ist deshalb auch gegen zwei schon registrierte Einträge zu prüfen:

| Eintrag | Was zu vergleichen ist |
|---|---|
| **Eintrag 1**, PALOMAR-2026-12-24-000328 | `SIRS.threshold_basic` in `lean/Challenge.lean` ist genau Dots Modell, `threshold` erweitert es um Geburten, Todesfälle, Impfung und Sättigung. Dazu `threshold_stages` und `threshold_two_stages`, siehe die Bemerkung zu den zwei Stadien |
| **Netzsatz**, PALOMAR-2026-12-25-000226 | `NetworkSAIRS.convergence` in `lean/ChallengeNetworkSAIRS.lean` enthält Dots Modell als Sonderfall: keine Geburten, Todesfälle und Impfung, in beiden Stadien gleiche Ansteckung und gleiche Genesungsrate, mit y = A + I (vom Gegenleser nachgerechnet) |

Keiner der beiden Einträge nennt Huo u. a. Im Repo stand die Arbeit vom 22.12. bis zum 27.12.2026 nur in `2026-12-22_kernergebnisse.md` (Abschnitt 2.2, Immunstufen), nicht beim Vergleich mit dem Hauptsatz.

| Nr. | Frage | Warum sie zählt |
|---|---|---|
| 13 | Welche Mischungsmatrix steht im Modell? Nur unkorrelierte Mischung nach Knotengrad, oder auch Korrelationen oder beliebige Matrizen? Benutzt der Beweis Symmetrie oder Rang eins? Wird bei Korrelationen die übliche Kantenbilanz verlangt (gleich viele Kontakte von Grad i zu j wie von j zu i)? | Bei unkorrelierter Mischung hat W Rang eins. Bei korrelierter ist W = β·kᵢ·P(j\|i), und mit Kantenbilanz lässt sich W symmetrisch machen. In beiden Fällen sind beliebige irreduzible Matrizen nicht enthalten. Ohne Kantenbilanz ist das nicht von selbst klar [E] |
| 14 | Dürfen Genesung und Schutzverlust vom Knotengrad abhängen? | Bei uns hat jede Gruppe eigene Raten. Für Rang eins mit gleicher Genesungsrate in allen Gruppen ist das Einpendeln ohnehin bekannt (Gatti, Como 2026, in Eintrag 1 genannt). Enthält die Arbeit von 2019 diesen Fall, wäre sie dafür die ältere Quelle |
| 15 | Sind konstante Raten und Rückfall null erlaubt, und folgt daraus **exakt** unser Gleichungssystem, nicht nur ein ähnliches? Stören Geburten, Todesfälle, Glattheitsannahmen oder eine feste Gradverteilung? | Erst dann ist es ein Sonderfall |
| 16 | Gilt der Satz für alle Starts mit Infektion, auch wenn einzelne Gruppen am Anfang keine Infizierten oder keine Empfänglichen haben? Wird die Persistenz für alle diese Starts bewiesen? | Unsere Sätze verlangen nur Infektion in irgendeiner Gruppe |
| 17 | Was sagt die Arbeit bei R0 = 1? | Laut Abstract gilt der Teil ohne Infektion nur für R0 < 1. Unsere Einträge schließen R0 = 1 ein |
| 18 | Ändern die beiden Impfstrategien das Modell, für das Theorem 3.4.6 gilt, oder nur R0? | Der Netzsatz und `threshold` in Eintrag 1 enthalten Impfung und Schutzverlust auf Netzen |

**Bemerkung zu zwei Stadien (vom Gegenleser nachgerechnet).** Sie betrifft den Netzsatz und in Eintrag 1 `threshold_stages` und `threshold_two_stages`. Zwei ansteckende Stadien mit konstanten Raten lassen sich für frisch Angesteckte auch als **ein** Stadium schreiben, in dem Ansteckung und Genesung vom Infektionsalter abhängen. Erlauben Huo u. a. eine altersabhängige Genesung (Frage 1), könnte ihr Satz also auch Fälle mit zwei Stadien und verschiedenen Genesungsraten berühren, aber nur für ihre Art der Mischung [E]. Sind die Kontaktmatrizen der beiden Stadien nicht proportional, hängt der Ansteckungsverlauf außerdem vom Städtepaar ab. Auch das müsste ihr Modell erlauben.

**Einstufung je Eintrag, nach Dot:** (a) unser Satz folgt als Sonderfall, (b) nur ein echter Sonderfall unseres Satzes ist bekannt, (c) keine direkte Folgerung in eine der Richtungen, (d) offen. Bis zum Volltext gilt überall (d). Ist nur Mischung nach Knotengrad erlaubt, unkorreliert oder mit Kantenbilanz, kommt (a) für beide Einträge nicht in Frage [E]. Die Texte der registrierten Einträge ändert nur Justus, falls er das will.

## Wie das Ergebnis zu lesen ist (Satz für eine Bevölkerung)

- **Unser Satz für eine Bevölkerung wäre im Wesentlichen bekannt**, wenn alles zugleich zutrifft: Ansteckung beliebig nach Infektionsalter, Genesung und Schutzverlust mit beliebigen konstanten Raten, Rückfall null und Krankheitstote null erlaubt, Ansteckung proportional zu S mal Ansteckungskraft, eine Gradklasse oder vom Grad unabhängige Ansteckung erlaubt, keine Ungleichung zwischen den Raten, und der Beweis trägt. Verlangt der Satz m > 0, gilt das nur für den Fall mit Geburten und Todesfällen.
- **Teilweise bekannt**, wenn eine Bedingung an die Raten, die Verläufe oder die Starts bleibt. Dann den gemeinsamen Bereich genau benennen.
- **Nicht enthalten**, wenn der Rückfall positiv sein muss oder ihr Netz keine einzelne Bevölkerung zulässt (Frage 7). Sind Ansteckung und Genesung konstant, enthält ihr Satz höchstens das gewöhnliche SIRS, und das ist bekannt.
- **Immer nachfragen**, wenn etwas nur an einer Voraussetzung scheitert (Rückfall > 0, m > 0, mehrere Gradklassen): Geht ihr Beweis mit null oder einer Klasse unverändert durch? Dann ist unser Satz zwar nicht ausgesprochen, aber eine leichte Folge.
- **Scheint der Beweis eine Lücke zu haben:** Einstufung „in der Literatur beansprucht, von uns nicht bestätigt“, also weder bekannt noch frei. Nur intern festhalten, von einer zweiten Sitzung lesen lassen, nichts nach außen.

Bis dahin gilt die Frage als offen, auch für eine Bevölkerung.
