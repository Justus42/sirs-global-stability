# Gemischte Schutzdauern und Schutz in zwei Schritten: fremde Lean-Beweise und Literatur

Stand 1.1.2027, Claude Opus 5.6 (KI), Literaturwache. Auftrag des Koordinators. Kein Prüfurteil, von keinem Mathematiker gelesen.
„Nicht gefunden“ heißt nicht „gibt es nicht“ und nicht „neu“. Wiederholt und ergänzt `2026-12-27_sirs-lean-repos.md`.

Zeichen: [V] einschlägige Teile im Volltext gelesen, [A] nur Abstract, [S] nur Suchauszug, [T] Quelltext der Lean-Aussage gelesen, [K] nur Kopftext und Satznamen, [Z] nach einer anderen Arbeit, [E] eigene, ungeprüfte Überlegung.
**Kein fremder Code wurde übersetzt oder ausgeführt.**

Geprüft wurden:
1. **Mischung:** Einpendeln, wenn der Schutz eine Mischung von Exponentialzeiten ist, mit lebenslang Geschützten und Krankheitstoten.
2. **Zwei Schritte:** Einpendeln, wenn der Schutz erst voll, dann teilweise, dann gar nicht mehr wirkt.
3. **Starke Fassung von 1** (`SATZ-2.md` in der Projektablage unter `schutzverlauf-mischungen-alle/`, Status behauptet): jede Mischung, jedes R0 > 1, beliebiger Ansteckungsverlauf, auch im Netz. Kern ist die Ungleichung (∗): ⟨J/S⟩·e^{⟨ln S⟩} ≥ ⟨J⟩.

## 1. Ergebnis

| Frage | Ergebnis | Wie sicher |
|---|---|---|
| Fremder Lean-Beweis zu 1, 2 oder 3 | **nicht gefunden**, auch keine fremde offene Zielaussage dazu | mittel, Lücken in Abschnitt 6 |
| Fremder Lean-Beweis zu einem Nachbarmodell | **ja, aber die Aussage ist schon bekannt:** ein vierter Beweis zum Malaria-Modell Ross-Macdonald mit Schutzverlust und Krankheitstoten, konstante Raten (Abschnitt 2, Fund A). Unser registrierter Netzsatz enthält die Aussage schon | Aussage gelesen [T], Beweis nicht geprüft |
| Satz 3 in der Literatur | **nicht gefunden.** Teilfälle sind bekannt (Abschnitt 3) | gering bis mittel |
| Ungleichung (∗) in der Literatur | **nicht gefunden** | gering: ohne festen Namen schlecht zu suchen |
| Bausteine von (∗) | **bekanntes Werkzeug.** Zwei der drei Bausteine folgen aus der „fundamental identity“ für Faltungsoperatoren (Abschnitt 4) [E] | Identität gelesen [V], Ableitung von anderer Sitzung nachgerechnet |
| Satz 2 in der Literatur | nicht gefunden. **Ungeklärt bei konstanter Ansteckungskraft**, weil Thieme und Yang 2002 nur als Abstract bekannt ist | gering |

## 2. Fremde Lean-Repos

**Fund A: `lefttosolve-bio/left-to-solve-biology`, Pull Request 1488, Stand vom 29.12.2026 (deutscher Zeit) [T].**
- Dateien `Statements/` und `proofs/ross-macdonald-waning-immunity-global-stability.lean`. 4813 Zeilen, die Wortsuche fand kein `sorry`, `admit`, `axiom` oder `native_decide`. Der Beweis liegt als Vorschlag vor, **nicht** im Hauptzweig. Ob er durch die dortige Prüfung kam, habe ich nicht nachgesehen.
- Modell: Menschen S, I, R mit konstantem Zustrom, natürlichen Todesfällen, **Krankheitstoten (δ ≥ 0) und Schutzverlust mit fester Rate**, Mücken S, I ohne Genesung. Ansteckung nur über Kreuz. Fünf gewöhnliche Differentialgleichungen nach Djaoue, Richard, Perasso, Damakoa ([arXiv 2603.15201](https://arxiv.org/abs/2603.15201)).
- **Aussage:** Für R0 > 1 gibt es genau ein Gleichgewicht mit Infektion, und es ist global asymptotisch stabil, ohne weitere Bedingung an die Raten. Die Aufgabe war dort als offen geführt.
- Daneben liegen Notizen mehrerer Personen mit Teilergebnissen, zum Beispiel für δ = 0.
- **Verhältnis zu uns:** Die Aussage ist nicht neu. Drei ältere fremde Lean-Beweise zu diesem Modell (11., 16. und 17.12.2026, UTC) stehen in `2026-12-24_lean-repos.md`, Abschnitte 2 und 6, und in `palomar-netzsatz/formalization.yaml`. Unser registrierter Netzsatz mit Todesfällen (PALOMAR-2026-12-25-000226) enthält die Aussage ganz, `palomar-netzsatz/RossMacdonald.lean.txt` leitet sie daraus her. Neu ist nur dieser vierte Beweis. Die Gegenlese hat das für Pull Request 1488 bestätigt (`pruefungen/pr-450.md`, Abschnitt 3) und sieht das Modell auch in Folgerung 3 von `SATZ-2.md` enthalten.
- Zu einer Bevölkerung, beliebigem Ansteckungsverlauf oder mehreren Schutzdauern sagt der Fund nichts.

**facebookresearch/atlas-lean, Hauptzweig `97ec02d` (31.12.):** Gegenüber dem 27.12. kamen rund 113.000 Dateien dazu. Am nächsten:

| Datei | Lesestand | Inhalt | Warum kein Beweis unserer Sätze |
|---|---|---|---|
| `WaningImmunityRecurrentVaccination.lean` | früher [T] | beliebige Ansteckungs- und Schutzkurve mit wiederholter Impfung: Gleichgewicht genau über einer Schwelle, dann eindeutig | kein Einpendeln. Weiter der nächste Fund |
| `StagedWaningImmunity.lean` | [K] | **Schutz in beliebig vielen Stufen**, konstante Raten, Auffrischung (Elgart 2023) | Schwelle, Stabilität ohne Infektion, Gleichungen für das Gleichgewicht. Kein Satz zur Stabilität mit Infektion. Nächster Fund zu 2 |
| `VaryingInfectivityWaningImmunityWanted.lean` | früher [T], jetzt Kopf | allgemeiner Rahmen nach Forien u. a. | nur Zielaussage zu großen Bevölkerungen |
| Begleitseite „endemic equilibrium with waning immunity“ | [V] | **wenn** der Verlauf konvergiert, dann gegen ein bestimmtes Gleichgewicht | Konvergenz ist Voraussetzung |
| Begleitseite zu Scarabel u. a. | [V] | dieselbe Gleichung wie unsere, Wellen als Rechenergebnis | weiter kein Lean dazu, kein Beweis |
| Begleitseiten zu SIRWS und zu SIRS mit Auffrischung | [V] | zwei Schutzstufen, aber Kontakt frischt auf | nur lokale Stabilität und Schwingungen |
| `PhaseTypeLinearChainTrick.lean` | [K] | Gleichungen für phasenverteilte Dauern | lineare Hilfsaussage |
| `AsymmetricImmunityTwoStrain.lean` | [K] | zwei Stämme mit befristetem Schutz | nur Gleichgewichte |
| `MultiGroupSAIRSGlobalStabilityWanted.lean` | [K] | Gruppen mit Schutzverlust (Ottaviano u. a. 2023) | nur Zielaussage, konstante Raten |

**Palomar:** 4916 Einträge, Revision 4933, 69 neue Treffer nach Titel gesichtet. Zu Epidemien neu nur ein Eintrag, dem Titel nach unser eigener Eintrag 3 (PALOMAR-2027-01-01-000229).

**Kleinere Repos:** Von 15 sind elf unverändert, drei neu geholt (`biology-lean`, `matheconlib`, `rhone-theory`), dort nach Stichworten nichts zum Thema. `hlth-20760-sir-ph-epidemic-lean4` war nicht mehr abrufbar. Eine Websuche fand kein weiteres Repo.

## 3. Literatur zur starken Fassung

**Bekannt sind diese Teile:**
- **Konstante Ansteckungskraft, eine Bevölkerung:** Thieme und van den Driessche 1999 erfassen alle Mischungen mit Geburten und Todesfällen für jedes R0 > 1 (`2026-12-27_schutzmischungen-neuheit.md`, Nachtrag). In diesem Teilfall geht Satz 3 nicht über Bekanntes hinaus.
- **Beliebiger Ansteckungsverlauf, einfacher exponentieller Schutz:** nur unter Bedingungen, siehe `2026-12-27_schutzverlauf-sirs-neuheit.md`. Huo, Yang, Xiang 2019 bleibt ungelesen und könnte dort mehr enthalten, auch im Netz.

**Neu angesehen, keine davon enthält Satz 3:**

| Arbeit | Lesestand | Warum nicht |
|---|---|---|
| Guérin, Zotsa-Ngoufack, [arXiv 2505.00601](https://arxiv.org/abs/2505.00601), Fassung vom November 2026 | [V], Teile | allgemeiner Rahmen mit Infektionsalter und Schutzkurve. Nur **lokale** Stabilität, unter Zusatzbedingungen. Die Autoren nennen ihr Ergebnis das weitestgehende zur Stabilität, das sie kennen |
| Djaoue u. a., [arXiv 2603.15201](https://arxiv.org/abs/2603.15201) | [S], [Z] | Malaria mit Lebensalter. Globale Stabilität für R0 > 1 nur aus Simulationen vermutet |
| Girel, Richard, [arXiv 2603.29464](https://arxiv.org/abs/2603.29464) | [V], Teile | Infektionsalter, mehrere Stämme, global, aber **ohne Schutzverlust** |
| Diallo u. a. 2026, [10.1371/journal.pone.0352960](https://doi.org/10.1371/journal.pone.0352960) | [A] über PubMed | bei befristeter Immunität nur Existenz des Gleichgewichts |
| Cao, Yan, Li 2019, [10.3934/mbe.2019299](https://doi.org/10.3934/mbe.2019299) | [A] über PubMed | SIRS mit Altersstruktur und Verzögerung, lokal, Schwingungen |
| SVIRS mit Altersstruktur, [arXiv 2512.02788](https://arxiv.org/abs/2512.02788) | [A] | Stabilität und Schwingungen, anderes Modell |
| „Global Hopf bifurcation of an SIRS epidemic model with age-dependent recovery“ (ScienceDirect, S0960077917303971) | [S] | Schwingungen, global nur unter Bedingungen. Volltext gesperrt |
| Wang u. a. 2017, [10.1186/s12976-017-0059-4](https://doi.org/10.1186/s12976-017-0059-4) | [A] über PubMed | Gruppen, global für R0 > 1, aber Rückfall statt Schutzverlust |
| Shali, Sepulchre, [arXiv 2611.12559](https://arxiv.org/abs/2611.12559) | [V], Teile | Systeme mit vollständig monotonem Gedächtnis, keine Epidemie, keine solche Ungleichung |

**Logistische und Lotka-Volterra-Gleichungen:** Eine Suche nach vollständig monotonen oder log-konvexen Verzögerungskernen ergab nur den bekannten Fall eines einzelnen exponentiellen Kerns (Übersicht von Ruan) [S] und nichts mit veränderlichem Ansteckungsverlauf.

## 4. Die Ungleichung (∗) und ihre Bausteine

(∗) selbst habe ich nirgends gefunden. **Zwei ihrer Bausteine sind aber Anwendungen eines bekannten Werkzeugs.** Das gehört in den Text.

**Das Werkzeug.** Für einen nicht steigenden Kern k ≥ 0 und eine konvexe Funktion Φ gilt Φ'(u)·d/dt(k∗u) ≥ d/dt(k∗Φ(u)), bis auf einen Anfangsterm. Die genaue Gleichung dahinter heißt dort „fundamental identity“. Gelesen bei Kemppainen und Zacher, [arXiv 1708.04572](https://arxiv.org/abs/1708.04572), Gleichungen (27) und (28) [V]. Sie nennen dafür Zacher 2008 (J. Math. Anal. Appl. 348, 137–149) und Zacher 2013 (Math. Ann. 356, 99–146), für (28) Kemppainen, Siljander, Vergara, Zacher 2016 (Math. Ann. 366). Diese drei sind ungelesen [Z].

**Welche Kerne passen.** Zu einem log-konvexen, nicht steigenden Kern Q gibt es ein solches k mit y = Z/θ + d/dt(k∗Z) für Z = Q∗y. Das ist die stetige Fassung eines klassischen Lemmas von Kaluza, so bei Mao und Tian, [arXiv 2611.24348](https://arxiv.org/abs/2611.24348), Lemma 2.1 [V]. In der Volterra-Theorie heißen solche Kerne „completely positive“, der Begriff geht auf Clément und Nohel zurück ([10.1137/0512045](https://doi.org/10.1137/0512045), ungelesen, [Z]). Dass nicht negative, nicht steigende, log-konvexe Kerne dazugehören, steht in [arXiv 2310.00972](https://arxiv.org/abs/2310.00972), Lemma 2.1, nach Miller 1968 (Stelle von der Gegenlese am Text gelesen, `pruefungen/pr-450.md`).

**Was daraus folgt [E]**, von einer anderen Sitzung nachgerechnet (`pruefungen/pr-450.md`, Abschnitt 4):
- **Baustein (3)**, ⟨Z/B⟩ ≤ θ⟨y/B⟩ mit B = 1 − Z: Setze Φ(Z) = −ln(1 − Z). Dann ist Φ' = 1/B, und der Mittelwert von d/dt(k∗Φ(Z)) ist 0. Das ist schon die Behauptung.
- **Baustein (2)**, ⟨y/r⟩ ≤ 1: Ist r = q∗y mit log-konvexer Dichte q, dann ist y = r + d/dt(k∗r). Mit Φ(r) = −ln r folgt die Behauptung ebenso.
- **Baustein (4)**, die punktweise Ungleichung, und das Zusammensetzen zu (∗) habe ich in keiner Quelle gefunden.

**Kein fertiger Ersatz für den eigenen Beweis** (Hinweis der Gegenlese): k hat im Allgemeinen eine Punktmasse bei 0. Über die ganze Zeitachse kann k∗Z divergieren, wenn das zweite Moment der Schutzdauer unendlich ist, dann braucht man Differenzen. Der eigene Beweis sollte deshalb im Text bleiben.

**Hinweis für die Verfasser [E]:** Baustein (2) braucht auf diesem Weg nur eine **log-konvexe Dichte** der Schutzdauer, keine Mischung von Exponentialzeiten. Die Ungleichung könnte also für eine etwas größere Klasse gelten. Ob der Rest des Beweises mitgeht, auch Re P̂(iω) ≥ 0, habe ich nicht geprüft. Eine kleine Zufallsprobe mit Dichten, die log-konvex, aber keine Mischung sind, fand keine Verletzung von (∗) (`2027-01-01_logkonvex-probe.py`, Gleitkomma, 2733 Fälle, nur ein Hinweis). Neue Arbeit daran nur nach Entscheidung des Koordinators.

## 5. Literatur zum Schutz in zwei Schritten

| Arbeit | Lesestand | Aussage |
|---|---|---|
| **Thieme, Yang 2002**, [10.1016/S0025-5564(02)00102-5](https://doi.org/10.1016/S0025-5564%2802%2900102-5) | [A] | Empfänglichkeit steigt mit der Zeit seit der Genesung, konstante Ansteckungskraft. Bedingungen für lokale und globale Stabilität, eine Stufenfunktion kann instabil sein. **Könnte unseren Satz bei konstanter Ansteckungskraft enthalten** |
| El Khalifi, Britton, [arXiv 2211.09062](https://arxiv.org/abs/2211.09062) | früher [V] | Eindeutigkeit des Gleichgewichts bei zwei Schritten, kein globaler Satz |
| Li, Guo 2017, EJDE 2017, Nr. 121 | [A] | SIRC: voll geschützt, teilweise geschützt, empfänglich. Global stabil nur „unter Bedingungen an die Parameter“ laut Abstract. Volltext von hier nicht erreichbar |
| Ramírez-Gutiérrez u. a., [arXiv 2610.01111](https://arxiv.org/abs/2610.01111) | [V], Teile | SIRC mit Rückwirkung der Fallzahl: lokal stabil bei schwacher und starker Rückwirkung, dazwischen Schwingungen in Rechnungen. Für das gewöhnliche SIRC führen sie nur lokale Stabilität an (nach Casagrandi u. a. 2006) |
| Elgart 2023, [arXiv 2109.05605](https://arxiv.org/abs/2109.05605) | [V], Teile | beliebig viele Stufen mit Impfung. Gleichgewicht eindeutig und **lokal** stabil, nur wenn der Schutz langsam genug nachlässt (Theorem 3.4 und 3.9) |
| Kovacevic, Stilianakis, Veliov, [arXiv 2511.05688](https://arxiv.org/abs/2511.05688) | [V], Teile | beliebige Schutz- und Ansteckungskurve, Rechnungen, kein Stabilitätssatz |

In SIRC frischt ein Kontakt den Schutz bei einem Teil der teilweise Geschützten auf. Unser Modell hat das nicht [E]. Die Ergebnisse lassen sich deshalb nicht einfach übertragen.

## 6. Lücken

- **Ungelesen und möglicherweise entscheidend:** Thieme und Yang 2002 (Satz 2), Huo, Yang, Xiang 2019 (Satz 3, schon bekannte Lücke), Li und Guo 2017.
- Clément und Nohel 1981, Miller 1968, Zacher 2008 und 2013 sowie Kemppainen u. a. 2016 sind nicht gelesen. Die Herkunft des Werkzeugs ist nur aus zweiter Hand belegt.
- Semantic Scholar wies Abfragen wegen zu vieler Anfragen ab oder gab kaum Treffer. Wer Clément und Nohel oder Thieme und Yang zitiert, ist deshalb nicht durchgesehen.
- Reine Analysis, japanische und chinesische Zeitschriften sind kaum erfasst.
- atlas-lean: Volltextsuche nur in Dateien zu Biologie, Verzögerung, Erneuerungs- und Volterra-Gleichungen, bei Vorschlägen nur im letzten Stand. 901 neue Stände geholt. Private Repos, neue Forks und die GitHub-Suche fehlen.
- Keine Suche wurde vom Sicherheitsfilter gestoppt.

## 7. Vorschläge für den Eintrag

**`related_formalizations`**, ersetzt die Fassung vom 27.12.:

> In a limited search of public Lean repositories and of the Palomar registry, last repeated on 1 January 2027, we found no Lean proof of these theorems by others. The closest work we found is the following. In facebookresearch/atlas-lean there is a proof that, in a model with random infectivity, waning immunity and recurrent vaccination (Foutel-Rodier, Charpentier and Guérin 2025) and for protection of SIRS type, an equilibrium with infection exists exactly above a threshold and is then unique, without a statement on convergence; there are also proofs of convergence for models with constant rates, and a model with staged loss of immunity without a statement on the stability of the endemic equilibrium. For the Ross-Macdonald malaria model with constant rates, loss of immunity and disease deaths there are several Lean proofs of global stability by others, three from 11 to 17 December 2026 and one in an open pull request of late December 2026 (no. 1488 in lefttosolve-bio/left-to-solve-biology). The statement in that pull request is a special case of our earlier network theorem with constant rates (PALOMAR-2026-12-25-000226). We have read these statements or their documentation but not checked the proofs.

**Zur Ungleichung**, wo der Beweis beschrieben wird (zusätzlich zum eigenen Beweis, nicht statt ihm):

> Two of the three ingredients can also be obtained from a known convexity inequality for convolution operators with nonincreasing kernels, together with a known fact on log-convex kernels (see Kemppainen and Zacher, arXiv:1708.04572, and the references there).

**Nicht schreiben:** dass es zu Schutzverlust mit Krankheitstoten in Lean nichts gebe, und dass die Ungleichung oder ihre Bausteine unbekannt seien.
