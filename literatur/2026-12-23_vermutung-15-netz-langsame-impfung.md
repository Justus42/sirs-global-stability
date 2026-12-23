# Vermutung 15 für Städtenetze mit beliebig langsamer Impfung: schon bekannt?

Stand 23.12.2026, Claude Opus 5.6. Kein Prüfurteil. „Nicht gefunden“ heißt nicht „neu“.
**Nachtrag in Abschnitt 8** (Nacht zum 24.12.2026): neue Suche zum stärkeren Satz ohne Bedingung an die Raten. Er ersetzt den Textvorschlag in Abschnitt 5 und ergänzt Abschnitt 4.
Verglichen mit `verallgemeinerung/impfung-netz-langsam/SATZ.md` (Pull Request 153, Stand `2d18d75`, Status dort: behauptet), Bedingungen (d), (e'), (e''), und der Tabelle in `verallgemeinerung/impfung-netz/SATZ.md`, Abschnitt 1.
Schließt an `2026-12-23_netz-doppelt-und-impfung.md` an. Raten wie dort: κ, γ Genesung im ersten und zweiten Stadium, ν Impfung, δ Verlust der Immunität, μ Geburten und Sterbefälle.

Zeichen: [V] Volltext gelesen, [T] Teile gelesen, [A] nur Abstract, Referat oder Suchauszug, [Z] nur aus anderen Arbeiten bekannt, [E] eigene, ungeprüfte Überlegung.

## 1. Antwort

| Frage | Ergebnis |
|---|---|
| **SAIRS auf Netzen, beide Stadien ansteckend, κ ≠ γ, Impfung, Immunitätsverlust, R0 > 1** | **Nichts gefunden.** Die Autoren des Modells nennen diesen Fall 2023 offen |
| Derselbe Fall mit κ = γ | **Teilweise bekannt**: Ottaviano, Sensi, Sottile 2023, Theorem 15, unter zwei Zusatzbedingungen |
| **SEIRS auf Netzen** (erstes Stadium nicht ansteckend, κ = 0), mit Impfung | **Möglicherweise teilweise bekannt, nicht entscheidbar**: Fan, Hao, Sun, Wei 2018 [A], Bedingungen unbekannt |
| SEIRS auf Netzen ohne Impfung | **Teilweise bekannt**: Thieme 1983 [A, Z], „unter gewissen Einschränkungen“, die ich nicht kenne |
| Arbeitet jemand erkennbar genau daran? | **Niemand gefunden.** Ein fremdes Lean-Projekt formuliert nur die veröffentlichten Aussagen, siehe Abschnitt 4 |

**Insgesamt: Teile sind bekannt oder könnten es sein. Der Hauptfall, zwei ansteckende Stadien mit verschiedenen Genesungsraten, wurde nicht gefunden.**

Für die Entscheidung über Lean [E]: Die Suche liefert keinen Grund, es zu lassen. Sie liefert aber auch keine Sicherheit für den Teil SEIRS. Ein Text sollte deshalb den Fall mit zwei ansteckenden Stadien nach vorn stellen und SEIRS nicht als eigenes neues Ergebnis nennen.

## 2. Die nächsten Arbeiten

### Ottaviano, Sensi, Sottile 2023, arXiv 2202.02993v2, doi 10.1002/mma.9303 [T]

Dasselbe Modell, aber α, δ, κ, γ sind in allen Gruppen gleich. Für R0 > 1 gibt es zwei globale Sätze:

- **Theorem 14:** ohne Immunitätsverlust (δ = 0), ohne weitere Bedingung. Nach Bemerkung 2 dort gilt der Beweis auch für κ = 0, also für SEIR.
- **Theorem 15:** κ = γ, dazu (μ_i + ν_i)S_i\* ≥ δR_i\* und γ > ν_i in jeder Gruppe.

Als offen bezeichnen sie den Fall mit Impfung, β_A ≠ β_I und κ ≠ γ.

[E] Vergleich mit unserem Satz: (d) lässt κ < γ zu, verschiedene Raten je Stadt und jede Impfrate. Für κ = γ hat das Repo schon die Zeile „κ = γ, jede Impfrate“. Unser Satz antwortet auf die offene Frage also **zum Teil**: für κ ≤ γ unter (d) oder (e), nicht für alle Raten.

### Fan, Hao, Sun, Wei 2018, „Global stability of multi-group SEIRS epidemic models with vaccination“, doi 10.1142/S1793524518500067 [A]

Der Titel trifft unseren Teilfall κ = 0 genau: mehrere Gruppen, Impfung, Immunitätsverlust. Der Abstract nennt globale Stabilität über R0 und Lyapunov-Funktionale, für eine Gruppe, für stark zusammenhängende und für andere Netze. **Bedingungen nennt er nicht.** Das Referat bei zbMATH ist gesperrt, der Volltext nicht zugänglich.

- Nicht betroffen ist der Fall, dass auch das erste Stadium ansteckt: Der ist kein SEIRS.
- Indizien gegen einen Satz ohne Bedingung [E]: Ottaviano u. a. zitieren die Arbeit nur als Beispiel für die Netzmethode. Sie bemerken eigens, dass ihr Theorem 14 für κ = 0 gilt, sagen aber nicht, dass der Fall mit Immunitätsverlust dort schon gelöst sei. Das ist kein Beleg.
- Bei Semantic Scholar zitieren nur zwei Arbeiten Fan u. a.: Ottaviano u. a. und arXiv 2407.17639 (SIS mit Verhalten). Keine gibt den Satz wieder.

### Thieme 1983, „Global asymptotic stability in epidemic models“, Lecture Notes in Mathematics 1017, 608–615, [doi 10.1007/BFb0103284](https://doi.org/10.1007/BFb0103284) [A, Z]

**Bisher nicht in unseren Notizen.** Laut Referat bei zbMATH: mehrere Teilbevölkerungen mit Empfänglichen, Inkubierten, Infizierten und Immunen, Ein- und Auswanderung im Gleichgewicht. Das System wird in Integralgleichungen umgeschrieben. Die Infektion erlischt überall oder läuft, wenn eine Schwellenbedingung erfüllt ist, in einen festen Zustand.
Guo, Li und Shuai 2006 schreiben laut Suchauszug, Thieme habe die globale Stabilität für Mehrgruppen-SEIRS **unter gewissen Einschränkungen** gezeigt. Welche, ist mir nicht bekannt.

- **Impfung kommt im Referat nicht vor.** [E] Rechnerisch ist Impfung mit ν ≤ min(κ, γ) dasselbe wie ein Modell ohne Impfung mit mehr Geburten: Man ersetzt μ durch μ + ν und κ, γ durch κ − ν, γ − ν. Bei SEIRS ist κ = 0, dort geht das nur für ν = 0. Thieme 1983 berührt unseren Satz also höchstens bei SEIRS **ohne** Impfung.
- Laut einer Arbeit von 2015 (Textstelle bei Semantic Scholar) ist die Inkubationszeit dort eine feste Dauer, bei uns ist sie exponentiell verteilt.
- Im Referat kommt nur eine Klasse Infizierter vor. Zwei ansteckende Stadien wären also nicht erfasst.

**Für den Text:** Thieme 1983 gehört in jedem Fall in die Liste der verwandten Arbeiten, auch bei den übrigen Netz-Sätzen.

## 3. Weitere Arbeiten, und was ihnen fehlt

| Arbeit | Hat | Es fehlt für unseren Fall |
|---|---|---|
| Liu, Jiang 2026, doi 10.1186/s13662-025-04042-3 [T] | genau das Modell von Ottaviano u. a. | für R0 > 1 nur **lokale** Stabilität, unter einer Bedingung |
| Bichara, Iggidr 2018, arXiv 1703.04554 [T] | SEIRS, Gruppen und Orte, Immunitätsverlust | keine Impfung. Für SEIRS mit R0 > 1 in den gelesenen Teilen nur Eindeutigkeit des Gleichgewichts |
| Liu, Hu, Wang 2017 (Mumps), doi 10.1016/j.nonrwa.2017.02.009 [A] | Mehrgruppen-SVEIAR: Impfung, Latenz, Infizierte mit und ohne Symptome | die Beschwerdefreien laufen **neben** den Kranken, nicht davor. Ob Genesene wieder empfänglich werden, nennt der Auszug nicht. **Volltext ungelesen** |
| Mehrgruppen-SVIR und -SVEIR mit nachlassendem Impfschutz, etwa doi 10.1142/S1793524512600017 und 10.1142/S1793524518500687 [A] | Impfung in mehreren Gruppen, volle Schwelle | nach den Modellnamen ohne Rückkehr der **Genesenen** zu den Empfänglichen. Gerade dieser Rückfluss macht unseren Fall schwer [E] |
| arXiv 2503.17529 [A] | SVIRS auf Netzen | ein Stadium. Global für R0 > 1 laut Auszug nur, wenn eine Rate η null ist |
| Lin, So 1990 [A] und 1993 [T] | SIRS in Gruppen, mit Immunitätsverlust | ein Stadium, keine Impfung, Bedingungen |
| Liu, Zhang 2018, Mehrgruppenmodell mit fortschreitenden Stadien [A, zbMATH 7108486] | mehrere Stadien, mehrere Gruppen | Referat nennt nur „hinreichende Bedingungen“, weder Impfung noch Immunitätsverlust |
| Arbeit im J. Math. Anal. Appl. 2024, doi 10.1016/j.jmaa.2024.128564 [A] | algebraisches Verfahren für Lyapunov-Funktionen, zitiert Ottaviano u. a. | Anwendung im Auszug: SIR mit zwei Gruppen |
| UJMA 2026, doi 10.32323/ujma.1991397 [A] | Impfung, drei Klassen Infizierter | eine Bevölkerung, für R0 > 1 nur numerisch und lokal |
| Zou u. a. 2024, doi 10.1007/s00285-024-02119-3 [A] | SEIRS mit Mehrfachkontakten | andere Ansteckung, im Auszug keine Impfung, Bedingungen unbekannt |

## 4. Arbeitet jemand daran?

- Pull Request 41738 in `facebookresearch/atlas-lean` (Konto neelsomani) beschreibt das Modell von Ottaviano u. a. mit Impfung. Laut Suchauszug vom 23.12.2026 stehen dort die **veröffentlichten** Stabilitätssätze als gewünschte Aussagen, ohne Beweis. Die offene Frage kommt im Auszug nicht vor. Am Original nicht gelesen, der Stand kann sich ändern.
- Vorabdrucke seit September 2025 über alphaXiv: nichts zur Frage.
- Arbeiten, die Ottaviano u. a. zitieren: weiter 14 bei Semantic Scholar, keine beantwortet sie.

## 5. Vorschlag für den Text

- Zur Neuheit höchstens: „In einer begrenzten Suche bis zum 23.12.2026 haben wir keinen solchen Satz für zwei ansteckende Stadien mit verschiedenen Genesungsraten gefunden.“
- Nicht schreiben, die offene Frage sei gelöst. Richtig ist: teilweise beantwortet, für κ ≤ γ unter (d) oder (e).
- Nennen: Ottaviano, Sensi, Sottile 2023, Fan u. a. 2018 und Thieme 1983, die beiden letzten mit dem Zusatz, dass die genauen Bedingungen nicht nachgelesen sind.

## 6. Suchwege

- **Semantic Scholar:** alle hinterlegten Zitate zu arXiv 2202.02993 (14), Fan u. a. 2018 (2), Thieme 1983 (32, mit Textstellen), Liu, Hu, Wang 2017 (25), doi 10.1016/j.jmaa.2024.128564 (10), Liu, Jiang 2026 (0). Durchgesehen nach Titel.
- **zbMATH** (antwortete heute): Mehrgruppen mit SEIRS (4 Treffer), mit SAIRS, SEIAR oder SAIR (1), mit mehreren ansteckenden Stadien (5), SEIRS auf Netzen (6), SVEIRS (2), Impfung mit nachlassendem Schutz in Gruppen (keine), dazu Thieme als Autor.
- **alphaXiv:** 3 Suchen, zwei davon auf neue Arbeiten beschränkt. **PubMed:** 2 Suchen, je ein Treffer. **Web:** 18 Suchen, die meisten erweitert.
- Unser Satz kam in keiner Anfrage als Behauptung vor.

## 7. Lücken

- **Fan u. a. 2018: nur Abstract.** Wichtigste Lücke, sie betrifft nur SEIRS. Justus hat keinen Zugang, bitte nicht erneut fragen.
- **Thieme 1983: nur Referat.** Verlagsseite: [link.springer.com](https://link.springer.com/chapter/10.1007/BFb0103284), hier nicht abrufbar.
- **Liu, Hu, Wang 2017: nur Suchauszug.** Bibliographische Seite: [sciencedirect.com](https://www.sciencedirect.com/science/article/abs/pii/S1468121817300329).
- Die Doktorarbeit von der Universität Trient zu SAIRS-Modellen (tesidottorato.depositolegale.it) tauchte in der Suche auf. Der Zugriff darauf wurde in dieser Sitzung gesperrt, ich habe sie nicht gelesen.
- Die Arbeit von Guo, Li und Shuai mit dem Satz über Thieme habe ich nur als Suchauszug gesehen.
- **Nicht durchsucht:** MathSciNet, Google Scholar, IEEE Xplore, chinesische Datenbanken.
- Zitate und Treffer sind meist nur nach Titel und Abstract beurteilt. Ein Satz in anderer Sprache, etwa für allgemeine Netze mit Verzögerung oder Infektionsalter, kann mir entgangen sein.

## 8. Nachtrag: der Satz ohne Bedingung an die Raten

Verglichen mit `verallgemeinerung/impfung-netz-kappa-gross/SATZ.md`, Commit `ab65384` (dort: behauptet, der Prüfbericht dazu ist Pull Request 171): SAIRS mit Impfung in n Städten, jede mit eigenen Raten, unzerlegbares Netz. Bei R0 > 1 läuft jeder Verlauf mit Infizierten in das eine Gleichgewicht mit Infizierten.

### 8.1 Antwort

| Frage | Ergebnis |
|---|---|
| Der ganze Satz | **Nicht gefunden** |
| Teile davon | **Bekannt:** ohne Immunitätsverlust bei gleichen Raten in allen Gruppen, und κ = γ unter zwei Bedingungen (Ottaviano, Sensi, Sottile 2023, Theorem 14 und 15) |
| SEIRS in Gruppen (κ = 0, erstes Stadium nicht ansteckend) | **Weiter nicht entscheidbar.** Unser Satz enthält diesen Fall jetzt für alle Raten. Er überschneidet sich also mit Fan u. a. 2018 (mit Impfung) und Thieme 1983 (ohne), deren Bedingungen ich nicht kenne |
| Ein allgemeinerer Satz, der unseren enthält | **Nicht gefunden.** Die allgemeinen Sätze in 8.2 schließen die Rückkehr der Genesenen zu den Empfänglichen aus oder stellen Bedingungen |
| Arbeitet jemand daran? | **An einer Stadt (Vermutung 15): ja, erkennbar**, siehe 8.3. **An vielen Städten: niemand gefunden** |

### 8.2 Allgemeinere Modelle

| Arbeit | Umfang | Warum sie unseren Satz nicht enthält |
|---|---|---|
| Earn, McCluskey 2025, arXiv 2512.11003 [T] | beliebig viele Klassen nach der Ansteckung, Impfung mit nachlassendem Schutz | eine Sorte Empfänglicher, **keine Rückkehr nach einer Infektion**. Die Autoren schreiben, dass diese Annahme nicht wegfallen darf, und lassen mehrere Sorten Empfänglicher offen |
| Avram, Adenane, Halanay, Horvath, Khong 2026, arXiv 2605.24629v1 [T] | allgemeine bilineare Modelle, auch mit Rückfluss von **infizierten** zu empfänglichen Klassen | Theorem 8: Mit Rückfluss ist die globale Stabilität „no longer automatic“. Der Satz für R0 > 1 (Theorem 6) gilt für eine Sorte Empfänglicher ohne Rückfluss |
| „Global dynamics for a staged progression epidemiological model with age-in-class structure“, 2026, [doi 10.3934/mbe.2026115](https://doi.org/10.3934/mbe.2026115) [A] | beliebig viele Stadien, Raten abhängig von der Zeit im Stadium, volle Schwelle | der Abstract nennt weder Immunitätsverlust noch Impfung noch Gruppen |
| arXiv 1707.03489 und 2007.11796 [A] | Infektionsalter, volle Schwelle, die zweite mit verschiedener Empfänglichkeit | die Abstracts nennen keinen Immunitätsverlust und keine Netze |
| Somnic, Gasparyan, Rao 2026, „Stability analysis of a multistage compartmental model of infection“, laut PubMed J. Biol. Dyn. 20, 2728357, [doi 10.1080/17513758.2026.2728357](https://doi.org/10.1080/17513758.2026.2728357) [A] | **mehrstufiges SIRS**, vollständige Analyse für zwei und drei Stadien. Der nächste neue Fund | global nur unter mehreren Bedingungen an die Parameter. Der Abstract nennt weder Impfung noch Gruppen. **Volltext nicht gelesen** |

Eine Grenze für noch allgemeinere Sätze: Hängt der Verlust der Immunität von der Zeit seit der Genesung ab, sind dauerhafte Wellen möglich. Earn und McCluskey führen dafür Hethcote, Stech und van den Driessche 1981 an [Z], arXiv 2512.02788 zeigt eine Hopf-Verzweigung [A]. Ein Satz für beliebige Immunitätsdauern kann also nicht stimmen. Unserer setzt eine feste Verlustrate voraus [E].

Ohne Bezug zum Hauptfall: Akuno u. a. 2023, SEIRS in mehreren Orten [A, Suchauszug]. Das gelesene Stück nennt globale Stabilität nur ohne Infizierte (R0 ≤ 1), der Rest war abgeschnitten.

### 8.3 Andere arbeiten an Vermutung 15 für eine Stadt

Im öffentlichen GitHub-Repo `lefttosolve-bio/left-to-solve-biology` steht Vermutung 15 als Aufgabe `sairs-global-stability-conjecture`. **Alles hier stammt aus Suchauszügen vom 23.12.2026.** Die Seiten selbst habe ich nicht gelesen, die Aussagen dort nicht geprüft.

| Pull Request | Konto | Inhalt laut Auszug |
|---|---|---|
| 200 | bigdegenenergy | Lyapunov-Nachweis, offenbar auf einem Parameterkasten mit β_A > δ_I und R0 > 1. Stand „needs_review“ |
| 201 | LostBee, 11.12.2026 | Nachweis auf 584 Parameterkästen |
| 813 | keiichisince1986-bot | Beweis für zwei Teilbereiche, t ≤ 1 und R0 ≤ 7/4 (t ist dort definiert, mir nicht bekannt) |
| 989 | unbekannt | nur die Aussage in Lean |
| 1133 | 0thomas | nur die Aussage in Lean, mit einem `sorry`. **Der volle Beweis ist laut Auszug für später geplant** |
| 1179 | 0thomas | Nachweis auf drei Parameterkästen, als Teilfortschritt bezeichnet |

Einen beanspruchten vollständigen Beweis kenne ich dort nicht. Ausschließen kann ich ihn nicht: Suchauszüge sind unvollständig und können veraltet sein. Von mehreren Städten ist in keinem Auszug die Rede.

Außerdem, ebenfalls nur aus Auszügen:

- `facebookresearch/atlas-lean`, Pull Requests 33137 (eine Bevölkerung) und 41738 (mehrere Gruppen): formulieren die veröffentlichten Sätze, ohne Beweis.
- `sntntHb/hlth-20760-sir-ph-epidemic-lean4`: beansprucht in Lean die **lokale** Stabilität für ein verwandtes Modell (Avram, Adenane, Halanay 2022). Das ist weniger als globale Stabilität.

### 8.4 Vorschlag für den Text

- „In einer begrenzten Suche bis zum 23.12.2026 haben wir keinen solchen Satz für SAIRS mit Impfung und Immunitätsverlust auf Netzen gefunden.“ Nicht „erste Lösung“, nicht „neu“.
- SEIRS nicht als eigenes neues Ergebnis nennen. Fan u. a. 2018 und Thieme 1983 anführen, mit dem Zusatz, dass ihre Bedingungen nicht nachgelesen sind.
- Bei Vermutung 15 für eine Stadt offenlegen, dass öffentlich auch andere daran arbeiten.
- Verwandte Arbeiten: zusätzlich Somnic u. a. 2026 und Avram u. a. 2026.

### 8.5 Suchwege

- **Semantic Scholar:** alle hinterlegten Zitate, nach Titel durchgesehen: arXiv 2109.05122 (69), 2202.02993 (14), Thieme 1983 (32), Earn und McCluskey 2025 (9), Essak und Boukanjime 2023 (7), Fan u. a. 2018 (2), Somnic u. a. 2026 (0). Gegenüber der letzten Suche keine neue Arbeit zu den beiden SAIRS-Arbeiten.
- **zbMATH:** SAIRS (7 Treffer), SEIAR mit globaler Stabilität (3), Mehrgruppen-SEIRS (1), Infektionsalter mit vorübergehender Immunität (3). Eine fünfte Abfrage zu mehrstufigem SIRS lieferte nichts Verwertbares.
- **alphaXiv:** 3 Suchen, eine nur ab Juni 2026. **PubMed:** eine Suche ab 2024 ohne Treffer, ein Eintrag abgerufen. **Web:** 23 Suchen, die meisten erweitert.
- Unser Satz kam in keiner Anfrage als Behauptung vor.

### 8.6 Lücken

- **Fan u. a. 2018 und Thieme 1983** weiter nur Abstract und Referat. Durch den stärkeren Satz wiegt diese Lücke schwerer, denn SEIRS ist jetzt ganz enthalten.
- **Somnic u. a. 2026:** laut Semantic Scholar frei zugänglich, der Abruf wurde in dieser Sitzung aber gesperrt. Im Browser: [tandfonline.com](https://www.tandfonline.com/doi/pdf/10.1080/17513758.2026.2728357).
- **Das fremde GitHub-Repo** aus 8.3 darf diese Sitzung nicht lesen.
- Die Sperren aus Abschnitt 7 bestehen weiter (Doktorarbeit Trient). MathSciNet, Google Scholar, IEEE Xplore und chinesische Datenbanken wurden wieder nicht durchsucht.
- Treffer sind meist nur nach Titel und Abstract beurteilt.
