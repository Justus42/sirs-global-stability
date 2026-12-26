# Einpendeln bei SIRS mit beliebigem Ansteckungsverlauf: Gibt es den Satz schon?

Suche in der Nacht zum 27.12.2026 deutscher Zeit, Claude Opus 5.6 (KI). Kein Prüfurteil, von keinem Mathematiker gelesen. „Nicht gefunden“ heißt nicht „gibt es nicht“.
Geprüft wird `verallgemeinerung/schutzverlauf-sirs/SATZ.md` (Status dort: behauptet).

[V] = einschlägige Abschnitte im Volltext gelesen, [A] = nur Abstract oder Referat, [S] = nur Suchauszug, [T] = nur Titel, [E] = eigene Überlegung, ungeprüft. „Früher [V]“ = in einem älteren Bericht dieses Repos im Volltext gelesen, diesmal nicht erneut geöffnet.

**Gesucht wurde nach**
1. der Ungleichung (∗): ⟨J/S⟩·exp⟨ln S⟩ ≥ ⟨J⟩ unter Bedingung (C) (Satz 1),
2. dem Einpendeln **einer** Bevölkerung für jeden zulässigen Ansteckungsverlauf, jedes R0 > 1 und jeden Start mit Infektion, wenn die Zeit bis zur Rückkehr der Empfänglichkeit (C) erfüllt, also auch beim gewöhnlichen SIRS (Folgerung 2 für eine Stadt),
3. demselben in Netzen, jede Stadt mit eigener Schutzdauer (Folgerung 2).

## 1. Antwort

| Frage | Ergebnis | Wie sicher |
|---|---|---|
| (1) Ungleichung (∗) | **Nicht gefunden**, auch keine verwandte Ungleichung mit Bernstein-Funktionen bei Epidemiemodellen | dünn: Eine Ungleichung ohne festen Namen lässt sich schlecht suchen |
| (2) eine Bevölkerung | **In dieser Allgemeinheit nicht gefunden. Teile sind bekannt**, siehe Abschnitt 2. Für das gewöhnliche SIRS mit weitgehend beliebigem Ansteckungsverlauf gibt es Sätze **mit Geburten und Todesfällen**. Alle gelesenen verlangen, dass der Schutz entweder sehr langsam oder schnell verloren geht | mittel: Nakata u. a. 2014 ist ungelesen und könnte entscheiden |
| (3) Netze | **Nicht gefunden.** Am nächsten sind Gruppenmodelle mit Verzögerung, deren Stabilität laut Abstract nur unter Zusatzbedingungen gezeigt ist | mittel: Muroya und Kuniya 2015, Huo u. a. 2019 und Nakata u. a. 2014 sind ungelesen |

**Der wesentliche Unterschied zu den gelesenen Sätzen:** Für gewöhnliches SIRS verlangt unser Satz keine Bedingung an R0 > 1, an die beiden Raten oder an den zulässigen Ansteckungsverlauf. Damit deckt er auch den medizinisch wichtigen Bereich ab, in dem der Schutz viel länger dauert als die Infektion, aber viel kürzer als das Leben. Dort greift keiner der gelesenen Sätze für jeden Ansteckungsverlauf und jedes R0.
Umgekehrt haben die Sätze von Chen, Enatsu, Muroya und anderen Geburten und Todesfälle, unser Modell nicht. Er ist also keine Verallgemeinerung von ihnen.

## 2. Eine Bevölkerung: die nächsten Arbeiten

| Arbeit | Lesestand | Aussage | Verhältnis zu unserem Satz |
|---|---|---|---|
| **Chen, Yang, Zhang 2014**, 10.3934/mbe.2014.11.449 | [V] | SIRS mit Infektionsalter, Ansteckungsfähigkeit β(a) beliebig, Geburten und Todesfälle (Rate μ > 0), Schutzverlust δ. Global stabil bei konstanter Genesungsrate, R0 > 1, **δ < μ und μS\* > δR\*** (Theorem 4.12) | **am nächsten.** Schutz müsste im Mittel länger halten als das Leben. Bei μ = 0, unserem Fall, greift der Satz nie |
| **Enatsu, Nakata, Muroya 2012**, 10.1016/j.nonrwa.2012.01.007 | [V] | SIRS mit verteilter Verzögerung in der Ansteckung, Geburten und Todesfälle. Global stabil, wenn **μ₁S\* ≥ δR\***. Beim einfachen Ansteckungsgesetz heißt das: jedes δ bei 1 < R0 ≤ 1 + μ₂/γ, darüber nur δ bis zu einer Grenze (Theorem 1.1) | sehr nah. Die Verzögerung liefert viele Ansteckungsverläufe, auch Latenz, aber nicht jeden [E]. Bei μ gegen 0 bleibt weder der R0-Bereich noch ein δ > 0 übrig [E] |
| **Muroya, Enatsu, Nakata 2011**, 10.1016/j.nonrwa.2010.12.002 | [V] | dasselbe Modell mit verteilter Verzögerung. Global stabil bei R0 > 1, wenn **γ < μ + δ** (Corollary 1.1) | sehr nah. Hier bleibt bei μ gegen 0 etwas übrig: γ < δ, also **Schutz im Mittel kürzer als die ansteckende Zeit** [E]. Dieser Teil unseres Satzes ist damit im Kern bekannt, wie schon bei Gripenberg für einzelne Verläufe. Die Voraussetzung (1.4) schließt das einfache Ansteckungsgesetz streng genommen aus. Der Beweis scheint es trotzdem zu tragen [E] |
| Nakata, Enatsu, Muroya 2011, „On the global stability of an SIRS epidemic model with distributed delays“ | nur nach Enatsu u. a. 2012 | Vorläufer mit gleichen Todesraten, gleiche Art Bedingung | wie oben |
| **Nakata, Enatsu, Inaba, Kuniya, Muroya, Takeuchi 2014**, 10.55937/sut/1424972727 | [A], Referat | Schutzverlust und Infektionsalter als Erneuerungsgleichung. Hinreichende Bedingung für lokale Stabilität, globale Stabilität „for several particular cases“ | **könnte entscheiden.** Welche Sonderfälle, steht nicht im Referat |
| Gripenberg 1981, 10.1090/qam/636238 | früher [V] | unser Modell für eine Bevölkerung, Schutzkurve und Ansteckungsverlauf beliebig. Konvergenz, wenn var(h) < 1 | überschneidet sich. Seine Bedingung verknüpft beide Verläufe und gilt für keine Schutzkurve bei **jedem** Ansteckungsverlauf (`schutzverlauf-klasse/SATZ.md`, Abschnitt 11) |
| Thieme, van den Driessche 1999 | früher [V] | beliebig verteilter Schutz, aber ansteckende Zeit exponentiell mit gleich bleibender Ansteckungsfähigkeit | gewöhnliches SIRS mit **konstanter** Ansteckungsfähigkeit ist damit bekannt. Mit Latenz trägt ihr Weg nach eigener Aussage nicht |
| Stech, Williams 1981 | nicht im Original gelesen | Kern von Satz 5 im Repo | nur λ̄ = βe^{−ct} |
| Nakata, Röst 2017, arXiv 1704.04225 | früher von einem Prüfer gelesen | SIS mit beliebiger, begrenzter Dauer | nur λ̄ = βP |
| Meehan, Cocks, McBryde, arXiv 2007.11796 | [V] | beliebiger Ansteckungsverlauf, global stabil für R0 > 1 | **kein Schutzverlust**, Nachschub nur durch Geburten |
| Earn, McCluskey, arXiv 2512.11003 | früher gelesen | ebenso | ebenso |
| Blyuss, Kyrychko 2010, arXiv 1201.4587 | [V] | Schutzdauer beliebig verteilt, Ansteckung gewöhnlich. Global stabil u. a. nur für μ > γ (Theorem 3) | anderer Schwerpunkt. Todesrate müsste über der Genesungsrate liegen |
| Yang, Saldaña, Scoglio 2023, arXiv 2303.15326 | [V] | Ansteckung, Genesung und Schutz mit beliebigem Verlauf, dazu Impfung. Gleichgewichte berechnet, Einpendeln in Simulationen beobachtet | kein Stabilitätssatz. Für Oszillationen verweisen sie auf die Literatur |
| Scarabel, Coldwell, Cassidy, arXiv 2511.09196 | [V], Teile | dasselbe Modell, numerisch | kein allgemeiner Satz genannt |
| Nevermann, Gros, arXiv 2411.02146 | [V] | SIRS mit verteilter Schutzdauer | nur Rechnungen |

**Folge für die Texte.** Nicht behaupten darf man, globale Stabilität bei Schutzverlust **und** beliebigem Ansteckungsverlauf sei unbehandelt: Chen u. a. 2014 und Enatsu u. a. 2012 zeigen sie bei langsamem, Muroya u. a. 2011 bei schnellem Schutzverlust. Alle drei gehören zitiert.

## 3. Netze und Gruppen: die nächsten Arbeiten

| Arbeit | Lesestand | Aussage | Verhältnis zu unserem Satz |
|---|---|---|---|
| **Muroya, Kuniya, Enatsu 2015**, „Global stability of a delayed multi-group SIRS epidemic model with nonlinear incidence rates and relapse of infection“, 10.3934/dcdsb.2015.20.3057 | [A] | mehrere Gruppen, Verzögerung, Schutzverlust, Rückfall. Für R0 > 1 zwei hinreichende Bedingungen, eine für kleine δ_k, eine für große | **am nächsten.** Die Ungleichungen stehen nicht im Abstract. δ_k ist nach den verwandten Arbeiten wohl der Schutzverlust [E]. Dann wäre für Gruppen der Fall schnellen Schutzverlusts mit Verzögerung **vermutlich bekannt**, der mittlere Bereich nach dem Abstract nicht |
| Muroya, Kuniya 2015, „… delayed multi-group SIRS epidemic model with cure rate and incomplete recovery rate“ 2015, 10.1142/S1793524515500485 | [A] | ähnlich, Stabilität laut Abstract unabhängig von den Verzögerungen | Bedingungen unbekannt |
| **Huo, Yang, Xiang 2019**, SIRS mit Infektionsalter und Rückfall auf einem skalenfreien Netz, 10.1016/j.jfranklin.2019.03.034 | [S] | laut Suchauszug global stabil für R0 > 1, ohne genannte Zusatzbedingung | **könnte entscheiden.** Gruppen nach Kontaktzahl sind ein Netz mit besonders einfacher Mischung. Geburten, Todesfälle und Bedingungen unbekannt |
| Gatti, Como, arXiv 2604.21065 | früher [V] | SIRS im Netz, global stabil | gewöhnliche Ansteckung, kein Verlauf seit Infektion |
| Muroya, Enatsu, Kuniya 2013, 10.1016/j.nonrwa.2012.11.005 | [A] | SIRS mit Gruppen, nur unter Bedingungen | gewöhnliche Ansteckung |
| Muroya, Kuniya 2014, 10.1016/j.aml.2014.07.005 | früher [V] | ebenso, bei schnellem Schutzverlust | ebenso |
| „Global Dynamics of a Multi-group SEIR Epidemic Model with Infection Age“ 2021, 10.1007/s11401-021-0294-1 | [T] | Gruppen und Infektionsalter | SEIR, also kein Schutzverlust |
| „… Multi-group SVEIR … Vaccination Age and Infection Age“ 2016, 10.1007/s10440-016-0044-7 | [T] | ebenso, mit Impfung | nach dem Namen kein Schutzverlust nach Genesung |
| Thieme 1983 (SEIRS in Gruppen), Hethcote, Thieme 1985 | [A] | nur unter Einschränkungen, beim zweiten nur lokal | Bedingungen unbekannt |

## 4. Ungelesen, könnte entscheiden

Nach Wichtigkeit. Von hier kam ich an keinen dieser Volltexte. Die Autorenseiten von Enatsu und Nakata führen 1 und 3 ohne PDF.

1. **Nakata u. a. 2014**, betrifft (2) und (3), vermutlich im Browser frei:
   <https://projecteuclid.org/journals/sut-journal-of-mathematics/volume-50/issue-2/Stability-of-epidemic-models-with-waning-immunity/10.55937/sut/1424972727.pdf>
2. **Huo, Yang, Xiang 2019**, betrifft (3): <https://doi.org/10.1016/j.jfranklin.2019.03.034>
3. **Muroya, Kuniya, Enatsu 2015**, betrifft (3): <https://www.aimsciences.org/article/doi/10.3934/dcdsb.2015.20.3057>. Von hier sind nur Abstract und Literaturliste lesbar. Ein früherer Link gab bei Justus einen Fehler 404.
4. **Zhang, Peng 2007**, SIRS mit Infektionsalter, betrifft (2): <https://doi.org/10.1016/j.jmaa.2006.09.061>. Nach Chen u. a. 2014 zeigen Arbeiten dieser Art meist nur lokale Stabilität.

Weniger wichtig: Gripenberg 1980 (periodische Lösungen), Bhattacharya, Adler 2012 (10.1007/s11538-012-9780-7), Feng, Thieme 2000 (10.1137/S0036139998347834), „Note on stability conditions for structured population dynamics models“ 2016 (10.14232/ejqtde.2016.1.78, nur Titel).

## 5. Suchweg und Lücken

- zbMATH: 25 Abfragen, einige mit Serverfehler. Semantic Scholar: Arbeiten, die Gripenberg 1981 (59), Stech und Williams 1981 (32), Chen u. a. 2014 (36), Nakata u. a. 2014 (19), Zhang und Peng 2007 (31), Thieme 1983 (32), Nakata und Röst (2) oder Forien u. a. (4) zitieren, nach Titel gesichtet. Dazu die Publikationslisten von Enatsu und Nakata und fünf Stichwortsuchen, drei davon wegen zu vieler Anfragen abgewiesen.
- alphaXiv und Websuche: SIRS mit Infektionsalter, Gruppen, Lyapunov-Funktionale, Bernstein- und vollständig monotone Kerne, geometrisches Mittel.
- **Lücken:** Zu (∗) wurde nur im Umfeld von Epidemien und Volterra-Gleichungen gesucht. In der reinen Analysis könnte sie unter anderem Namen stehen. Japanische und chinesische Zeitschriften sind kaum erfasst. Fremde Lean-Repos wurden zu diesem Satz nicht eigens durchsucht.
- Keine Suche wurde vom Sicherheitsfilter gestoppt.

## 6. Vorschlag für eine Formulierung

> For SIRS models with infection-age-dependent infectivity and demography, global stability of the endemic equilibrium is known when immunity is lost slowly (Enatsu, Nakata and Muroya 2012; Chen, Yang and Zhang 2014) or quickly (Muroya, Enatsu and Nakata 2011). Our model has no demography, and for the ordinary SIRS durations the statement has no condition on the rates. In a limited search we did not find it, or its network version, in the literature. Several related papers, in particular Nakata et al. 2014, were not available to us in full.
