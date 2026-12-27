# Einpendeln bei SIRS mit beliebigem Ansteckungsverlauf: Gibt es den Satz schon?

Suche in der Nacht zum 27.12.2026 deutscher Zeit, Claude Opus 5.6 (KI). Kein Prüfurteil, von keinem Mathematiker gelesen. Nach den Befunden aus `pruefungen/pr-358.md` überarbeitet. „Nicht gefunden“ heißt nicht „gibt es nicht“.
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
| (2) eine Bevölkerung | **Ungeklärt, auch für den Kernfall. Teile sind bekannt**, siehe Abschnitt 2. In den gelesenen Arbeiten steht der Satz in dieser Allgemeinheit nicht. Huo, Yang, Xiang 2019 könnten ihn aber ganz oder teilweise enthalten, falls dort eine einzige Gradklasse ohne Rückfall erlaubt ist (Abschnitt 8). Für SIRS mit exponentiellem Schutz, **mit Geburten und Todesfällen**, gibt es Sätze zur globalen Stabilität. Keiner der gelesenen greift für jeden Ansteckungsverlauf **und** jedes R0 > 1 **und** alle Raten | gering, solange Huo u. a. 2019 ungelesen ist. Die Übersicht von Nakata u. a. 2014 ist gelesen und enthält ihn nicht. Von den späteren Arbeiten sind die zitierenden und die Suchtreffer nach Abstract gesichtet (Abschnitt 7), eine vollständige Übersicht ist das nicht. **Peng, Yang 2020 und Huo, Yang, Xiang 2019 sind nur als Abstract bekannt und könnten Teile vorwegnehmen** (Abschnitt 8) |
| (3) Netze | **Ungeklärt.** In den gelesenen Arbeiten nicht gefunden. Aber Huo, Yang, Xiang 2019 beanspruchen laut Abstract globale Stabilität für R0 > 1 bei SIRS mit Infektionsalter auf einem skalenfreien Netz, ohne dort eine Zusatzbedingung zu nennen (Wortlaut von Justus weitergegeben, Abschnitt 8) | gering: Von Huo u. a. 2019 und Muroya, Kuniya, Enatsu 2015 ist nur das Abstract bekannt |

**Der wesentliche Unterschied zu den gelesenen Sätzen:** Für gewöhnliches SIRS verlangt unser Satz keine Bedingung an die beiden Raten, an die Höhe von R0 > 1 oder an den zulässigen Ansteckungsverlauf. Damit deckt er auch den medizinisch wichtigen Bereich ab, in dem der Schutz viel länger dauert als die Infektion, aber viel kürzer als das Leben.

**Geburten und Todesfälle (nachgeführt am 27.12.2026).** Eine für alle gemeinsame Sterberate je Stadt ist jetzt als Folgerung 3 in `verallgemeinerung/schutzverlauf-sirs/SATZ.md`, Abschnitt 6, aufgenommen, Status behauptet. Die Idee stammt aus `pruefungen/pr-358.md`, Abschnitt 4, die genauen Voraussetzungen aus `pruefungen/pr-360.md`. Hält sie, dann gilt nach der Wiedergabe der Arbeiten in Abschnitt 2:
- **Chen, Yang, Zhang 2014, Theorem 4.12:** enthalten, ohne δ < μ und ohne μS\* > δR\*.
- **Enatsu, Nakata, Muroya 2012, Theorem 1.1:** nur überschnitten. Erfasst ist der Fall gleicher Sterberaten mit einfachem Ansteckungsgesetz, dort ohne die Bedingung μ₁S\* ≥ δR\*. Verschiedene Sterberaten und allgemeine Ansteckungsgesetze sind nicht erfasst.
- **Muroya, Enatsu, Nakata 2011, Corollary 1.1:** ebenso nur die Fassung für das einfache Ansteckungsgesetz, die ihre Voraussetzung (1.4) ausschließt, dort ohne γ < μ + δ.

„Verallgemeinerung“ dieser Arbeiten ohne Zusatz wäre also falsch. Zur Frage, die Nakata u. a. 2014 offen lassen (Modell (5.1), feste Latenz): Ob sie seither jemand beantwortet hat, steht in Abschnitt 7: keine gesicherte Antwort gefunden, eine ungelesene Arbeit könnte sie sein. Nach Angabe des Prüfers beginnt die Genesung dort mit der Ansteckung. Ohne Krankheitstote fiele die Frage dann unter Folgerung 3 (behauptet), mit Krankheitstoten nicht. Für eine Genesung erst nach der Latenz gilt das nicht.

## 2. Eine Bevölkerung: die nächsten Arbeiten

| Arbeit | Lesestand | Aussage | Verhältnis zu unserem Satz |
|---|---|---|---|
| **Chen, Yang, Zhang 2014**, 10.3934/mbe.2014.11.449 | [V] | SIRS mit Infektionsalter, Ansteckungsfähigkeit β(a) beliebig (beschränkt, gleichmäßig stetig), Geburten und Todesfälle (Rate μ > 0), Schutzverlust δ. Global stabil bei konstanter Genesungsrate k, R0 > 1, **δ < μ und μS\* > δR\*** (Theorem 4.12) | **am nächsten**, was den Ansteckungsverlauf angeht. Im Wortlaut müsste der Schutz im Mittel länger halten als das Leben. Die Autoren benutzen den Satz freier, auch für δ > μ: Dann bliebe nur μS\* > δR\*, bei 1 < R0 ≤ 1 + μ/k also jedes δ. Für μ gegen 0 bleibt von beiden Fassungen nichts übrig |
| **Enatsu, Nakata, Muroya 2012**, 10.1016/j.nonrwa.2012.01.007 | [V] | SIRS mit verteilter Verzögerung in der Ansteckung, Geburten und Todesfälle. Global stabil, wenn **μ₁S\* ≥ δR\***. Beim einfachen Ansteckungsgesetz heißt das: jedes δ bei 1 < R0 ≤ 1 + μ₂/γ, darüber nur δ bis zu einer Grenze (Theorem 1.1) | sehr nah. Die Verzögerung entspricht λ̄(a) = β(a)e^{−(μ₂+γ)a} mit **nie fallendem**, ab einem Alter h konstantem β (Nakata u. a. 2014, Assumption 4.1). Latenz gehört dazu, ein kurzer Ansteckungsgipfel mit Ruhe danach nicht. Bei μ gegen 0 bleibt weder der R0-Bereich noch ein δ > 0 übrig [E] |
| **Muroya, Enatsu, Nakata 2011**, 10.1016/j.nonrwa.2010.12.002 | [V] | dasselbe Modell mit verteilter Verzögerung. Global stabil bei R0 > 1, wenn **γ < μ + δ** (Corollary 1.1) | sehr nah. Hier bleibt bei μ gegen 0 etwas übrig: γ < δ, also **Schutz im Mittel kürzer als die ansteckende Zeit** [E]. Bekannt ist dieser Teil **nur für dieselbe Klasse von Verläufen wie bei Enatsu** (nie fallendes β), nicht für jeden. Die Voraussetzung (1.4) schließt das einfache Ansteckungsgesetz streng genommen aus, Nakata u. a. 2014 führen den Beweis dafür aus (Theorem 4.6) |
| Nakata, Enatsu, Muroya 2011, „On the global stability of an SIRS epidemic model with distributed delays“ | nur nach Enatsu u. a. 2012 | Vorläufer mit gleichen Todesraten, gleiche Art Bedingung | wie oben |
| **Nakata, Enatsu, Inaba, Kuniya, Muroya, Takeuchi 2014**, 10.55937/sut/1424972727, frei: <https://tus.repo.nii.ac.jp/record/871/files/05-SUTJM14-31-nakata.pdf> | [V] | Übersicht: SIRS mit Ansteckung, Genesung und Sterblichkeit nach Infektionsalter, **exponentiellem** Schutz, Geburten und Todesfällen. Bei konstanter Genesungsrate **lokal** stabil für jedes β und jedes δ (Theorem 3.6). **Global** nur für konstantes β ohne Bedingung (Theorem 4.1, nach J. Chen 2004) und für nie fallendes β unter den Bedingungen von Enatsu 2012 oder Muroya 2011 (Theorem 4.3 und 4.6) | **enthält unseren Satz nicht.** Die Autoren schreiben, dass diese Bedingungen nicht alle Parameter abdecken, und stellen die globale Stabilität bei fester Latenz als offene Frage |
| Cheng, Yang 2012, Canad. Appl. Math. Quart. 20, 115–133 | nur nach Nakata u. a. 2014 | gewöhnliches **SEIRS** (Latenz, ansteckende Zeit und Schutz je exponentiell), global stabil | **unser Satz enthält das nicht:** Bei der Summe dreier Exponentialzeiten ist (1/f̂−1)/z ein Polynom zweiten Grades, konvex und keine Bernstein-Funktion. (C) gilt also nicht. SEIRS darf nicht als miterfasst genannt werden |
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

**Ungelesen, gehört aber in diese Reihe:** Huo, Yang, Xiang 2019 (Abschnitte 3 und 8). Mit nur einer Gradklasse wäre ihr Netz eine einzige Bevölkerung.

**Folge für die Texte.** Nicht behaupten darf man, globale Stabilität bei Schutzverlust **und** einem Ansteckungsverlauf nach Infektionsalter sei unbehandelt. Chen u. a. 2014, Enatsu u. a. 2012 und Muroya u. a. 2011 zeigen sie unter Bedingungen. Alle drei gehören zitiert, dazu die Übersicht von Nakata u. a. 2014.

## 3. Netze und Gruppen: die nächsten Arbeiten

| Arbeit | Lesestand | Aussage | Verhältnis zu unserem Satz |
|---|---|---|---|
| **Muroya, Kuniya, Enatsu 2015**, „Global stability of a delayed multi-group SIRS epidemic model with nonlinear incidence rates and relapse of infection“, 10.3934/dcdsb.2015.20.3057 | [A] | mehrere Gruppen, Verzögerung, Schutzverlust, Rückfall. Für R0 > 1 zwei hinreichende Bedingungen, eine für kleine δ_k, eine für große | **am nächsten.** Die Ungleichungen stehen nicht im Abstract. Das Abstract nennt die δ_k „recovery rates“, also Genesungsraten. Nach den Gleichungen im Referat bei zbMATH ist δ_k der **Schutzverlust** (Abschnitt 8). Für Gruppen mit Verzögerung sind damit Teilfälle bei langsamem und schnellem Schutzverlust **möglicherweise bekannt, falls der Rückfall dort null sein darf**. Das sagen Abstract und Referat nicht, die genauen Bedingungen auch nicht |
| Muroya, Kuniya 2015, „… delayed multi-group SIRS epidemic model with cure rate and incomplete recovery rate“ 2015, 10.1142/S1793524515500485 | [A] | ähnlich, Stabilität laut Abstract unabhängig von den Verzögerungen | Bedingungen unbekannt |
| **Huo, Yang, Xiang 2019**, SIRS mit Infektionsalter und Rückfall auf einem skalenfreien Netz, 10.1016/j.jfranklin.2019.03.034 | [A], siehe Abschnitt 8 | laut Abstract global stabil für R0 > 1, ohne genannte Zusatzbedingung (Wortlaut von Justus weitergegeben) | **könnte entscheiden.** Gruppen nach Kontaktzahl sind ein Netz mit besonders einfacher Mischung. Geburten, Todesfälle und Bedingungen unbekannt |
| Gatti, Como, arXiv 2604.21065 | früher [V] | SIRS im Netz, global stabil | gewöhnliche Ansteckung, kein Verlauf seit Infektion |
| Muroya, Enatsu, Kuniya 2013, 10.1016/j.nonrwa.2012.11.005 | [A] | SIRS mit Gruppen, nur unter Bedingungen, nach Nakata u. a. 2014 ähnlich wie bei Enatsu 2012 | gewöhnliche Ansteckung |
| Muroya, Kuniya 2014, 10.1016/j.aml.2014.07.005 | früher [V] | ebenso, bei schnellem Schutzverlust | ebenso |
| „Global Dynamics of a Multi-group SEIR Epidemic Model with Infection Age“ 2021, 10.1007/s11401-021-0294-1 | [T] | Gruppen und Infektionsalter | SEIR, also kein Schutzverlust |
| „… Multi-group SVEIR … Vaccination Age and Infection Age“ 2016, 10.1007/s10440-016-0044-7 | [T] | ebenso, mit Impfung | nach dem Namen kein Schutzverlust nach Genesung |
| Thieme 1983 (SEIRS in Gruppen), Hethcote, Thieme 1985 | [A] | nur unter Einschränkungen, beim zweiten nur lokal | Bedingungen unbekannt |

## 4. Ungelesen, könnte entscheiden

Nach Wichtigkeit. Von hier kam ich an keinen dieser Volltexte.

1. **Huo, Yang, Xiang 2019**, betrifft (3) und möglicherweise den Kernfall (2): <https://doi.org/10.1016/j.jfranklin.2019.03.034>. Prüfliste für den Volltext: `2026-12-27_huo-2019-pruefliste.md`
2. **Muroya, Kuniya, Enatsu 2015**, betrifft (3): <https://www.aimsciences.org/article/doi/10.3934/dcdsb.2015.20.3057>. Von hier sind nur Abstract und Literaturliste lesbar. Ein früherer Link gab bei Justus einen Fehler 404.
3. **Zhang, Peng 2007**, SIRS mit Infektionsalter, betrifft (2): <https://doi.org/10.1016/j.jmaa.2006.09.061>. Nach Chen u. a. 2014 zeigen Arbeiten dieser Art meist nur lokale Stabilität.
4. **Peng, Yang 2020**, SEIRS mit verteilter Verzögerung, betrifft (2) und die Frage zu (5.1): <https://cqnuj.cqnu.edu.cn/cqsfdxxbzrb/article/abstract/200613?st=article_issue>. Nachgetragen, gehört der Wichtigkeit nach an die erste Stelle, siehe Abschnitt 7.

Erledigt: Nakata u. a. 2014, frei beim Archiv der Universität, gefunden vom Prüfer (Abschnitt 2).

Weniger wichtig: Cheng, Yang 2012 (SEIRS), Gripenberg 1980 (periodische Lösungen), Bhattacharya, Adler 2012 (10.1007/s11538-012-9780-7), Feng, Thieme 2000 (10.1137/S0036139998347834), „Note on stability conditions for structured population dynamics models“ 2016 (10.14232/ejqtde.2016.1.78, inzwischen [A]: nur lokale Stabilität).

## 5. Suchweg und Lücken

- zbMATH: 25 Abfragen, einige mit Serverfehler. Semantic Scholar: Arbeiten, die Gripenberg 1981 (59), Stech und Williams 1981 (32), Chen u. a. 2014 (36), Nakata u. a. 2014 (19), Zhang und Peng 2007 (31), Thieme 1983 (32), Nakata und Röst (2) oder Forien u. a. (4) zitieren, nach Titel gesichtet (die 19 zu Nakata u. a. 2014 inzwischen nach Abstract, Abschnitt 7). Dazu die Publikationslisten von Enatsu und Nakata und fünf Stichwortsuchen, drei davon wegen zu vieler Anfragen abgewiesen.
- alphaXiv und Websuche: SIRS mit Infektionsalter, Gruppen, Lyapunov-Funktionale, Bernstein- und vollständig monotone Kerne, geometrisches Mittel.
- **Lücken:** Zu (∗) wurde nur im Umfeld von Epidemien und Volterra-Gleichungen gesucht. In der reinen Analysis könnte sie unter anderem Namen stehen. Japanische und chinesische Zeitschriften sind kaum erfasst. Fremde Lean-Repos wurden zu diesem Satz nicht eigens durchsucht.
- Keine Suche wurde vom Sicherheitsfilter gestoppt.

## 6. Vorschlag für eine Formulierung

Fassung des Prüfers (`pruefungen/pr-362.md`, Abschnitt 4), mit Geburten und Todesfällen. „Admissible“ ist hier im Text erklärt. Auf Modell (5.1) verweist sie nicht. Das sollte so bleiben, solange Peng, Yang 2020 ungelesen ist (Abschnitt 7). Für die drei nur als Abstract bekannten Arbeiten gilt die Fassung in Abschnitt 8. Sie gehört ans Ende des Absatzes unten. Die beiden letzten Sätze der Fassung des Prüfers („In a limited search we did not find …“ und „Some related papers …“) sind dafür gestrichen, auch für eine Bevölkerung.

> For SIRS models with births, deaths and a constant recovery rate, global stability of the endemic equilibrium has been proved under conditions on the rates: by Chen, Yang and Zhang (2014) for infection-age-dependent infectivity, and by Enatsu, Nakata and Muroya (2012) and Muroya, Enatsu and Nakata (2011) for distributed delays; see the survey by Nakata et al. (2014), which notes that these conditions do not cover all parameters. We give a hand proof, not yet read by a mathematician, that for the ordinary SIRS durations and mass-action incidence every solution with infection converges to the endemic equilibrium whenever R0 > 1, for every admissible infectivity profile (bounded, and nobody transmits after the end of their protection) and without a condition on the rates. It covers a closed population, and also births and deaths if all individuals of a city die at the same constant rate and newborns are susceptible. It does not cover disease-induced deaths, unequal death rates or nonlinear incidence, which some of the papers above allow.

## 7. Nachtrag: Ist die Frage aus Nakata u. a. 2014 seither beantwortet?

Suche am 27.12.2026 deutscher Zeit, Claude Opus 5.6 (KI), nach den Befunden aus `pruefungen/pr-364.md` überarbeitet. Gemeint ist die Frage in Abschnitt 5 der Übersicht, ob das endemische Gleichgewicht von Modell (5.1) immer global stabil ist. (5.1) ist SIRS mit Geburten und Todesfällen und fester Verzögerung der Ansteckungsfähigkeit.

**Ergebnis: Eine gesicherte Antwort wurde nicht gefunden. Eine Arbeit, von der nur das Abstract lesbar war, könnte die Antwort enthalten.**

**Peng, Yang 2020**, „Threshold dynamical behaviors for an SEIRS epidemic model with distributed delay“, J. Chongqing Normal Univ. (Nat. Sci.), Heft 6, chinesisch, 10.11721/cqnuj20200604, zbMATH 7366081 [A].
- Modell laut Abstract: SEIRS, allgemeines nichtlineares Ansteckungsgesetz, verteilte Verzögerung, Übertragung auf Neugeborene.
- Aussage laut Abstract: Für R0 > 1 ist das einzige endemische Gleichgewicht global asymptotisch stabil, die Verzögerung ändert daran nichts. Genannt werden nur Annahmen an das Ansteckungsgesetz, keine an die Raten.
- Offen: die Gleichungen und die genauen Voraussetzungen, ob eine **feste** Verzögerung erfasst ist, ob die Genesung wie in (5.1) mit der Ansteckung beginnt oder erst nach der Latenz, ob weitere Bedingungen im Text stehen und ob der Beweis trägt. Beginnt die Genesung erst nach der Latenz, ist es ein anderes Modell als (5.1), und Folgerung 3 erfasst es im Allgemeinen nicht [E].
- Die Seite der Zeitschrift war von hier gesperrt.

**Die 19 Arbeiten, die Nakata u. a. 2014 zitieren (Semantic Scholar), nach Abstract.** 15 haben eines, keine davon beantwortet die Frage. Es geht dort um andere Modelle (SIR, SIS, Cholera), um Rechnungen, Verzweigungen, lokale Stabilität oder Existenz von Gleichgewichten. Ohne Abstract blieben vier:
- **Nakata, „Note on stability of an SIRS epidemic model“**, RIMS Kôkyûroku 1994 (2016), S. 6–11, bei Semantic Scholar unter 2017, frei: <https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1994-02.pdf>. Gefunden und gelesen vom Prüfer, nicht von mir (`pruefungen/pr-364.md`, Befund 1). **Keine Antwort:** SIRS ohne Geburten und Todesfälle, ohne Latenz, mit fester Schutzdauer τ, global stabil nur für γτ < 1.
- Enatsu, „Dynamical behavior of integral equations in epidemiology“ [V], frei: <https://www.rs.tus.ac.jp/k-seminar/data-2015/enatsu1.pdf>, gefunden vom Prüfer. **Keine Antwort:** eine Seite Vortragszusammenfassung, die auf die Übersicht von 2014 verweist und offene Fragen für δ > 0 und R0 > 1 ankündigt. Dass Semantic Scholar genau diesen Text meint, ist wahrscheinlich, nicht gesichert.
- Zwei Doppeleinträge von Arbeiten zu anderen Fragen.

**Spätere Arbeiten der Autoren.** Durchgesehen wurden die Publikationslisten von Enatsu und Nakata, nicht die von Inaba, Kuniya, Muroya und Takeuchi. Eine Arbeit mit vollständiger globaler Stabilität für SIRS mit Verzögerung steht dort nicht. Am nächsten:

| Arbeit | Lesestand | Warum keine Antwort |
|---|---|---|
| Enatsu, Nakata 2014, 10.3934/mbe.2014.11.785 | [A] | SIRS mit verteilter Verzögerung, nur lokale Stabilität |
| Muroya, Enatsu, Li 2014, 10.1080/00207160.2013.790534 | [A] | SIRS mit Verzögerung (Computerviren), nur hinreichende Bedingungen |
| Muroya, Kuniya 2015 und Muroya, Kuniya, Enatsu 2015 (Abschnitt 3) | [A] | Gruppen, laut Abstract nur hinreichende Bedingungen |
| Fushimi, Enatsu, Ishiwata 2018; Nakata, Röst 2018 | [T] | SIS |

**SIRS und SEIRS mit Verzögerung ab 2014, andere Autoren.**

| Arbeit | Lesestand | Warum keine Antwort |
|---|---|---|
| Wei, Liu 2019, SEIRS mit fester Latenz, zbMATH 7112609 | [A] | endemisches Gleichgewicht nur lokal stabil, sonst Fortbestehen |
| Yuan, Yan, Fu 2023, SEIRS mit Alter und Verzögerung, 10.3934/cpaa.2023093 | [S] | ebenso |
| Yin 2020, SEIRS mit Altersstruktur und Verzögerung, 10.3390/math8030455 | [A] | nur lokal |
| Chen, Hu, Liao 2016, SEIRS, zbMATH 6634405 | [A] | die Verzögerung kann destabilisieren, anderes Ansteckungsgesetz, vermutlich feste Schutzdauer [E] |
| Barbarossa, Polner, Röst 2017, 10.1137/16M1077234 | [A] | Auffrischung der Immunität, Gleichgewicht kann instabil werden |
| Liu, Li, Sun 2017, 10.1155/2017/6376502, und Liu, Sun, Li 2017, 10.1186/s13662-017-1367-z | [A] | SIRS auf Netzen nach Kontaktzahl, nur hinreichende Bedingungen |
| Yuan, Bélair 2014, SEIRS mit Latenz und befristetem Schutz, 10.1007/s00285-013-0720-4 | [S], vom Prüfer | bei exponentiellem Schutz nur lokale Stabilität behauptet, bei fester Schutzdauer Schwingungen möglich |
| Wanduku 2017, 10.1016/j.amc.2016.09.001 | [S], vom Prüfer | Modell mit zufälligen Störungen für Krankheiten mit Überträgern |
| Elazzouzi u. a. 2019, arXiv 1812.09626 | [V] | globale Stabilität für jedes R0 > 1, aber **SIRI**: Genesene werden wieder ansteckend, nicht wieder empfänglich |

Nur dem Titel nach bekannt und nicht ausgeschlossen: Teng, Wang, Nie 2015 (zeitdiskret, 10.1002/mma.3389) und Chauhan u. a. 2017 (10.1007/978-981-10-3758-0_24).

**Lücken.** Die Abfragen nach Autorennamen bei zbMATH scheiterten. Viele Abstracts sind dort aus Lizenzgründen gesperrt. Chinesische und japanische Zeitschriften sind kaum erfasst, und gerade dort liegt der mögliche Treffer. Keine Suche wurde vom Sicherheitsfilter gestoppt.

**Folge für die Texte.** Solange Peng, Yang 2020 ungelesen ist, sollte nirgends stehen, unser Satz beantworte eine offene Frage. Zusatz zur Formulierung in Abschnitt 6 (überholt, siehe die Fassung in Abschnitt 8):

> The abstract of Peng and Yang (2020, in Chinese) states, under assumptions on the incidence function, global stability of the endemic equilibrium whenever R0 > 1 for an SEIRS model with distributed delay and vertical transmission; we could not access the paper and do not know how its model and assumptions relate to ours.

## 8. Nachtrag: drei Arbeiten, von denen nur das Abstract bekannt ist

27.12.2026, Claude Opus 5.6 (KI). Justus hat die drei wichtigsten offenen Arbeiten über Dot (KI) nachsehen lassen. Volltexte waren nicht verfügbar. Dot gibt die Abstracts sinngemäß auf Deutsch wieder. Was hier „laut Dot“ heißt, stammt aus dieser Wiedergabe. **Alle drei bleiben „nur Abstract gelesen“.**

**Ergebnis:** Keines der Abstracts entscheidet, ob unser Satz oder Teile davon schon bekannt sind. Zwei der drei sprechen aber von globaler Stabilität für R0 > 1, ohne eine Bedingung an die Raten zu nennen. Das kann heißen, dass es keine gibt, oder nur, dass das Abstract sie weglässt.

| Arbeit | Aussage laut Abstract | Selbst nachgesehen | Was sich ändert |
|---|---|---|---|
| **Huo, Yang, Xiang 2019**, 10.1016/j.jfranklin.2019.03.034 | SIRS mit Infektionsalter **und Rückfall** auf einem skalenfreien Netz. Laut Dot: ohne Infektion global stabil für R0 < 1, endemisches Gleichgewicht global stabil für R0 > 1 (Lyapunov-Funktional). R0 = 1 wird nicht beansprucht | Abstract bei Semantic Scholar: Modell, asymptotische Glattheit, Persistenz und der Teil ohne Infektion stimmen. **Der Satzteil zum endemischen Gleichgewicht fehlt dort**, der Text bricht an den Zeichen < und > ab. Er ist jetzt im Wortlaut da, weitergegeben von Justus (unter der Tabelle). Das Archiv der Universität Lanzhou war von hier nicht erreichbar, bei zbMATH ist der Text gesperrt | Von [S] zu [A]. **Die wichtigste offene Arbeit, für Netze (3) und für den Kernfall mit einer Bevölkerung (2)**, siehe unten |
| **Peng, Yang 2020**, 10.11721/cqnuj20200604 | SEIRS, allgemeines Ansteckungsgesetz, verteilte Verzögerung, Übertragung auf Neugeborene. Global stabil für R0 > 1 unter Annahmen an das Ansteckungsgesetz | Zusammenfassung bei zbMATH (7366081): stimmt mit Dots erster Wiedergabe überein. In seinem Nachtrag nennt Dot den Abstract nicht verifiziert, die Zeitschriftenseite war nicht abrufbar. Als Beleg zählt hier nur zbMATH | **Nichts gegenüber Abschnitt 7.** Dot hält ebenso fest, dass Art der Verzögerung und Annahmen offen bleiben |
| **Muroya, Kuniya, Enatsu 2015**, 10.3934/dcdsb.2015.20.3057 | Gruppen, SIRS mit Verzögerung, nichtlinearem Ansteckungsgesetz und Rückfall. Endemisches Gleichgewicht: hinreichende Bedingungen für kleine δ_k, weitere für große δ_k | Referat bei zbMATH (6488085, G. Karakostas): **feste** Verzögerungen τ_kj, Geburten b_k und Sterblichkeit μ_k. In der Gleichung für S_k steht +δ_k R_k, δ_k ist also der Schutzverlust. Die Stabilitätsbedingungen nennt auch das Referat nicht | Die Vermutung in Abschnitt 3 zur Bedeutung von δ_k ist bestätigt. Teilfälle für Gruppen mit fester Verzögerung sind möglicherweise bekannt, falls der Rückfall (σ_k R_k) null sein darf. Das sagen Abstract und Referat nicht |

**Wortlaut bei Huo u. a.** Justus hat am 27.12.2026 die entscheidende Passage des englischen Abstracts weitergegeben, von der [Verlagsseite](https://www.sciencedirect.com/science/article/abs/pii/S0016003219304909):

> „the endemic equilibrium is globally asymptotically stable by constructing suitable Lyapunov functional if R₀ > 1“

Eine Zusatzbedingung nennt die Passage nicht. Die Seite selbst ist von hier gesperrt, wir haben sie nicht gesehen. Die Voraussetzungen des Satzes bleiben ungeprüft.

**Weitere Angaben von Dot zu Huo u. a. (von uns nicht nachgesehen).** Einen freien Volltext fand Dot nicht. Frei sichtbar seien nur Auszüge: Die Theoreme 3.2.2 und 3.4.6 handeln vom Schwellenverhalten, die Gruppen sind nach Knotengrad gebildet, und R0 ist eine gewichtete Summe über die Gradklassen.

**Fundstellen aus Dots schriftlichem Nachtrag (27.12.2026).** Genaue Angabe: Hai-Feng Huo, Peng Yang, Hong Xiang, J. Franklin Inst. **356**(13), 7411–7443 (2019). Dot kam nach eigener Angabe nicht an die Artikelseite. Den englischen Abstract hat Dot auf der [Autorenseite bei Elsevier](https://www.sciencedirect.com/author/7006032671/haifeng-huo) gefunden und mit einer [zweiten Fundstelle](https://eurekamag.com/research/103/646/103646417.php) abgeglichen. Der Nachtrag gibt ihn nur sinngemäß wieder. Der Wortlaut oben stammt aus der Nachricht von Justus, der dafür die Artikelseite nennt. [OpenAlex](https://openalex.org/W2955772286) und [DBLP](https://dblp.org/rec/journals/jfi/HuoYX19) führen die Arbeit laut Dot als nicht frei zugänglich. Selbst geprüft haben wir das nicht: Elsevier, die zweite Fundstelle und DBLP sind von hier nicht erreichbar, OpenAlex haben wir nicht erneut versucht. Ergänzend aus dem Abstract bei Semantic Scholar: Die Arbeit vergleicht zwei Impfstrategien und untersucht in Simulationen den Einfluss von Infektionsalter und Knotengrad.

**Betrifft auch registrierte Einträge.** Dots Vergleichsmodell ist das Netz mit konstanten Raten, also `SIRS.threshold_basic` aus Eintrag 1 (PALOMAR-2026-12-24-000328). Der Netzsatz (PALOMAR-2026-12-25-000226) enthält es ebenfalls. Beide nennen Huo u. a. nicht. Der Volltext ist deshalb auch gegen sie zu prüfen, siehe Prüfliste, „Zweiter Vergleich“.

**Offene Frage für den Kernfall.** Ihr Netz ist vermutlich spezieller als unseres, weil nur die Kontaktzahl die Gruppen unterscheidet. Für **eine** Bevölkerung hilft uns das nicht: Mit nur einer Gradklasse könnte ihr Satz unseren Fall ganz oder teilweise enthalten. Ob das so ist, entscheidet erst der Volltext. Was dort nachzusehen ist, steht in `2026-12-27_huo-2019-pruefliste.md`.

**Was bei Huo u. a. offen ist:** Geburten und Todesfälle, die genaue Rolle des Rückfalls und ob er null sein darf, Voraussetzungen an Ansteckungsverlauf und Raten, die Art der Mischung im Netz, und ob der Beweis trägt. Unser Modell hat keinen Rückfall, dafür beliebige Kontakte zwischen Städten mit je eigener Schutzdauer. Auch wenn ihr Satz ohne Zusatzbedingung gilt, folgt unser Netzsatz daraus also nicht ohne Weiteres [E]. Ein Teilfall könnte bekannt sein.

**Folge für die Texte**
- Den Satz „In a limited search we did not find this statement, or its network version, in the literature“ nicht verwenden, solange diese Arbeiten ungelesen sind, auch nicht für eine Bevölkerung allein. Er ist wörtlich richtig, liest sich aber wie ein Anspruch.
- Am Ende der Fassung in Abschnitt 6 und statt des Zusatzes in Abschnitt 7:

> Our literature search was limited, and several related papers were available to us only through abstracts, reviews or citations. Three of them matter most here. The abstract of Huo, Yang and Xiang (2019) states global asymptotic stability of the endemic equilibrium for R0 > 1 for an SIRS model with infection age and relapse on a scale-free network. If their setting admits a single degree class and no relapse, this result may contain the theorem for one population proved here, wholly or in part. Muroya, Kuniya and Enatsu (2015) give sufficient conditions for global asymptotic stability of the endemic equilibrium in a multi-group SIRS model with discrete delays, nonlinear incidence and relapse. Peng and Yang (2020, in Chinese) state such stability for R0 > 1, under assumptions on the incidence function, for an SEIRS model with distributed delay and vertical transmission. We do not know the exact hypotheses of these results and cannot say whether they cover the theorem proved here or special cases of it.

- Der Satz zu Huo u. a. stützt sich auf die von Justus weitergegebene Originalpassage. Die Voraussetzungen ihres Satzes sind ungeprüft.
