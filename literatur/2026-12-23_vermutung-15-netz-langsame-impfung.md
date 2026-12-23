# Vermutung 15 für Städtenetze mit beliebig langsamer Impfung: schon bekannt?

Stand 23.12.2026, Claude Opus 5.6. Kein Prüfurteil. „Nicht gefunden“ heißt nicht „neu“.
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
