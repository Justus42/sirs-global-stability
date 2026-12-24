# Gegenlesen des Netzsatzes durch ChatGPT (Dot)

Dieser Kopf stammt von Claude Opus 5.6, der Sitzung, die die Texte des Eintrags geschrieben hat. **Der Bericht darunter ist unverändert.**

- **Wer:** ChatGPT (Dot, OpenAI), 24.12.2026. Modellversion nicht bestätigt. Justus hat den Bericht übergeben.
- **Gelesen:** Stand `5aa0694`, dazu der Unterschied bis `cb61915`: die drei Aussagen mit Definitionen, die Übersetzung in die Bibliothek, der Zusammenbau der Fälle, Texte und Metadaten, das Original in arXiv- und Verlagsfassung.
- **Nicht geleistet, nach eigener Angabe:** kein Lean-Lauf, innere Hilfssätze nicht nachgerechnet, die fünf fremden Beweise nicht Zeile für Zeile, Fan u. a. und Thieme nicht im Volltext.
- **Zeilennummern** im Bericht meinen den Stand `5aa0694`.

| Befund | Nachgeprüft | Folge |
|---|---|---|
| K1, 181 und 183 vorher mergen, Prüfungen am endgültigen Commit | Stimmt | stand schon in der Checkliste |
| K2, Verlagsfassung gleich | **Stimmt**, an der Verlagsfassung selbst nachgesehen (S. 14048 bis 14050, 14052, 14053, 14057, 14060, 14066): Modell, Annahme 1, Lemma 2, Theoreme 4, 5, 6, 9, 14, 15 und die offene Frage. Beweise nicht verglichen | in Metadaten, `EXPLAINER.md` und Checkliste eingetragen |
| K2, Index j statt i | **Stimmt.** (6), (9) und (10) in arXiv 2202.02993v2 und in der Verlagsfassung gelesen: dort steht μ_i. V⁻¹ steht rechts, also gehören die Faktoren zu den Spalten | Begründung ergänzt |
| K2, atlas-lean 41738 bestätigt den Index | Die Datei dort: **stimmt**, vom Literaturthread am Quelltext gelesen, sie nennt ausdrücklich eine Berichtigung der Quelle. Der Kommentar des Prüfprogramms: **nicht gesehen** | Datei verlinkt, Kommentar nur als Angabe von Dot |
| K3, Vergleich mit der Quelle nur im gemeinsamen Bereich und mit unserem R0 | Stimmt, bei γ = 0 verlangt `Rates.Valid` μ > 0 | Abstract ergänzt, kürzer als vorgeschlagen |
| K4, Matrix für Anteile oder Personen | Stimmt: diag(N) K diag(N)⁻¹, gleicher Spektralradius. In `ChallengeNetworkSAIRS.lean` steht es schon | `EXPLAINER.md` ergänzt |
| K4, Wellen | Stimmt | „waves that do not die down cannot occur“ |
| K4, Vermutung 15, „given nonnegative rates“ | Stimmt | Abstract ergänzt |
| K5, Angaben zur Gegenlese überholt | Stimmt | in Metadaten und `EXPLAINER.md` eingetragen, mit Umfang |

---

# Unabhängige Gegenlese des vorgesehenen Palomar-Netzsatzes

24.12.2026. **Lesestand:** `5aa0694dd01ed3fcf7be6c8f488030c61d7a40e4`, [PR #164](https://github.com/Justus42/sirs-global-stability/pull/164), noch Entwurf. Keine Änderung oder Kommentar im Repository.

## 1. Urteil zuerst

| Gegenstand | Urteil | Belegart / Reichweite |
|---|---|---|
| `solutions`, `extinction`, `convergence` | Inhalt entspricht den Klartexten, keine versteckte zusätzliche mathematische Voraussetzung gefunden | eigenständig gelesen, Übersetzung und Randfälle hergeleitet |
| Challenge/Solution | alle drei Signaturen und die dazwischen verwendeten Modelldefinitionen stimmen textlich überein | nachgerechnet, kein eigener Kernellauf |
| Beweisarchitektur | vier Fälle decken sämtliche zugelassenen Raten; Zusammenführung und Schwelle sind im Aufruf korrekt | gelesen und Anschluss geprüft; nicht alle inneren Ungleichungen unabhängig neu hergeleitet |
| Literatur | Hauptfortschritt gegenüber 2023 plausibel neu; Einzelstadt früher bearbeitet und ausdrücklich abgegrenzt | Original 2023 und Preprint 2023 verglichen; weitere Literatur nur gezielt geprüft |
| R0-Index | j statt i richtig, auch in der publizierten Fassung steht der alte Index; externe Bestätigung bereits vorhanden | selbst hergeleitet, Original und Atlas-Review gelesen |
| Einreichungsform | keine mechanische Auffälligkeit bei den statischen Tests; zwei erforderliche Merges und finaler grüner CI-Stand ausstehend | 267 Lean-Dateien und Metadaten geprüft; CI beobachtet |

**Empfehlung:** Den Netzsatz vor dem älteren Eintrag einreichen, nach den unten stehenden Textpräzisierungen und grüner Prüfung des tatsächlichen Einreichungs-Commits. Ich finde keinen mathematischen Einreichungsblocker in der Aussage oder ihrem Anschluss an den Bibliothekssatz. Das ist keine neue vollständige Gegenrechnung aller Hilfsbeweise; ein eigener Lean-Lauf fehlt.

## 2. Was Lean tatsächlich behauptet

Alle drei Sätze arbeiten mit `Fin n`, zeitlich konstanten reellen Raten und der gemeinsamen Voraussetzung `Rates.Valid` (`lean/ChallengeNetworkSAIRS.lean`, Z. 95–106). Beide Kontaktmatrizen sind komponentenweise nichtnegativ; ihre Summe ist irreduzibel. In jeder Gruppe sind α > 0, δ_I+μ > 0, γ+μ > 0; sämtliche übrigen Raten sind ≥ 0. Insbesondere keine Ordnung der beiden Genesungsraten, keine Obergrenze für die Impfrate, keine Symmetrie der Kontakte und keine Homogenität der Gruppen. Lebenslange Immunität ist nur bei positiver natürlicher Erneuerung der jeweiligen Gruppe umfasst. Erkrankungsbedingte Sterblichkeit, Neugeborenenimpfung sowie Zeitabhängigkeit gehören nicht zu diesem Modell.

- **`solutions` (Z. 208–213):** Zu jedem nichtnegativen Anfangsvektor mit gruppenweise Summe eins existiert ein Verlauf für sämtliche t ≥ 0; er bleibt im selben Zustandsraum; jeder weitere die ODE erfüllende Verlauf mit demselben Start stimmt auf der ganzen nichtnegativen Zeitachse überein. Werte für negative Zeiten sind bewusst nicht Gegenstand der Eindeutigkeit.
- **`extinction` (Z. 217–219):** Bei R0 ≤ 1 existiert kein zulässiges Gleichgewicht mit Infektion. Das infektionsfreie Gleichgewicht ist relativ zum zulässigen Zustandsraum Lyapunov-stabil und wird von jedem zulässigen Anfangszustand erreicht (im Limes). Das schließt die Gleichheit R0 = 1 trotz Impfung ein.
- **`convergence` (Z. 225–232):** Bei R0 > 1 ist das infektionsfreie Gleichgewicht relativ zum zulässigen Zustandsraum nicht stabil. Es existiert genau ein zulässiges endemisches Gleichgewicht. In jeder Gruppe sind S, A, I positiv und S < S₀; R ist positiv, wenn δ_A, δ_I oder ν positiv ist. Das Gleichgewicht ist Lyapunov-stabil. Alle Anfangszustände mit A_j > 0 für ein j oder I_j > 0 mit mindestens einer positiven ausgehenden I-Kontaktrate konvergieren dorthin. Die übrigen Anfangszustände konvergieren zum infektionsfreien Gleichgewicht.

**Eigene semantische Prüfung.** `Admissible`, `Solves`, `Endemic`, `Stable`, `Attracts`, `Fades`, `DiesOut` (Z. 148–200) sind die üblichen mathematischen Prädikate in Komponentenform; keine Definition enthält die gewünschte Konvergenz als zusätzliche Eingangshypothese. `Solves` schreibt die vier Differentialgleichungen wirklich für jedes t ≥ 0 vor; die Existenz wird gesondert bewiesen, also ist die Stabilitäts- bzw. Konvergenzaussage nicht durch leere Lösungsquantifikation erzeugt. Die beiden Startklassen sind exakte Komplemente. Die Bezeichnung `Infectious` ist als *noch ansteckungsfähig, einschließlich späterer Progression* zu verstehen: ein positives A ist aufgrund α > 0 auch dann im Attraktionsgebiet, wenn erst I Ansteckungsfähigkeit hat. Ein positives I ohne ausgehende I-Kontakte kann demgegenüber ausheilen, ohne neue A zu erzeugen. Das ist der Grund für den bewusst gegenüber „somebody is infected“ abweichenden Satz.

Eine Gleichgewichtslösung mit A_j = 0 muss wegen (δ_I+μ)I_j = α A_j auch I_j = 0 haben. Damit ist das Endemic-Prädikat (irgendein A oder I ungleich null) korrekt an die Bibliotheksdefinition gekoppelt. `n=0` ist formal mitquantifiziert und inhaltlich degeneriert; für den Satz über reale Netze genügt n ≥ 1, und es entsteht kein zusätzlicher behaupteter nichttrivialer Fall.

## 3. Anschluss an den Bibliotheksbeweis

Gelesen: `lean/SIRS/VaccinatedNetwork/{Statement,GeneralStatement,GeneralMain,Assembly,RestCert,Threshold,ThresholdStatement}.lean`, `lean/SIRS/Demography/Statement.lean`, `lean/SIRS/TwoStage/Statement.lean`, `lean/SolutionNetworkSAIRS.lean`, Beweisübersicht `verallgemeinerung/impfung-netz-alle-raten-lean/BEWEIS.md`.

- Der Umbenennung δ_A↦κ, δ_I↦γ, γ↦δ entsprechen exakt die Felder von `toParams` (Solution Z. 165–170); `Basic` hat genau die elf Bedingungen aus `Valid`.
- Addition der vier Gleichungen liefert (S+A+I+R−1)' = −μ(S+A+I+R−1). Bei zulässigem Start folgt Summe eins durch den Integrationsfaktor exp(μt). Das stellt `sum_eq` (Z. 174–188) her. Damit ist die Reduktion auf (A,I,R) eine echte Äquivalenz, keine unbewiesene Zusatzannahme (Z. 190–227).
- Gleichgewicht und Zulässigkeit werden in beide Richtungen übertragen (Z. 231–273). Da S=1−A−I−R, folgt die Äquivalenz der Stabilitätsdefinitionen über eine Dreiecksungleichung mit Faktor drei (Z. 281–311), und ebenso die Konvergenz von S aus den drei restlichen Komponenten (Z. 313 ff.). Die Schlussbeweise verwenden `everyNetworkTheorem` und keine alte stärkere `Params.Valid`-Bedingung.
- `GeneralMain.lean`: Fallunterscheidung δ=0; andernfalls κ≤γ; andernfalls `CondA` oder nicht `CondA`. Sie ist vollständig. Die letzte Variante ist der neue `RestCert`. Die Zusammenführung `globallyStable_of_cert` (`Assembly.lean`, Z. 218–355) erhält die Zertifikate je Gruppe und benutzt positive Gewichte, Endemizität, Zulässigkeit, Untergrenze der Suszeptiblen, einen kompakten Bereich und den strengen Lyapunov-Schluss. Ich sehe auf dieser Ebene keinen ausgelassenen Fall und keine vorausgesetzte Konvergenz. Die detaillierte positive Kernungleichung in `KernelOne/Two.lean` und sämtliche transitive Lean-Beweisschritte sind nicht von mir unabhängig neu gerechnet.

## 4. Befunde vor Einreichung

### K1 – mittel, offener technischer Abschluss

`palomar-netzsatz/CHECKLISTE.md`, Abschnitt Offen; die Verweise auf die Dateien aus #181 und #183 sind nur nach deren Merge im vorzulegenden Snapshot vollständig. Beide waren beim Abruf offen. Workflow am exakten Kopf 5aa0694…: [Lean Run 564](https://github.com/Justus42/sirs-global-stability/actions/runs/51527109441), Status queued beim Abruf. Nicht den alten Kopf oder einen noch ungetesteten Mergecommit einreichen. Nach Merge den tatsächlichen vollen SHA und beide grünen Jobs kontrollieren. Danach sind die von der CI geprüften Dateien eindeutig zuordenbar.

### K2 – mittel, Literaturpräzisierung: publizierte Fassung und externe Bestätigung verfügbar

`palomar-netzsatz/formalization.yaml`, Z. 40–47; `EXPLAINER.md`, Z. 62–63; `CHECKLISTE.md` und `BEWEIS.md`, Abschnitt 2.

Ich habe **die endgültige [Wiley-Fassung (2023), DOI 10.1002/mma.9303](https://onlinelibrary.wiley.com/doi/full/10.1002/mma.9303)** und [arXiv 2202.02993v2](https://arxiv.org/html/2202.02993v2) verglichen. Die Modellgleichungen (1)–(3), Annahme 1, Lemma 2, Theoreme 5, 6, 9, 14, 15 und Schlussabschnitt stimmen in den relevanten Punkten überein. Insbesondere steht in der finalen Wiley-Fassung in (6), (9), (10) weiter μ_i statt μ_j. In der Diskussion nennt die Arbeit als offen die Kombination verschiedener Kontaktmatrizen und verschiedener Genesungsraten bei nachlassender Immunität. Die neuen Aussagen decken diese innerhalb ihrer expliziten Annahmen ab. (Nicht alle Beweise der Quelle neu geprüft.)

Eigene Nachrechnung des Index: Setze D_A = diag(α_j+δ_Aj+μ_j), D_I = diag(δ_Ij+μ_j), P = diag(α_j), X = diag(S₀j). Dann sind F = [[Xβ_A, Xβ_I],[0,0]] und V = [[D_A,0],[-P,D_I]]. Die obere linke Ecke von FV⁻¹ ist Xβ_A D_A⁻¹ + Xβ_I D_I⁻¹ P D_A⁻¹, genau `nextGen`. Bei Rechtsmultiplikation durch eine Diagonalmatrix sind die Faktoren an die Spalten gebunden. Der Index j ist daher korrekt. Bei gleichem μ in der Quelle stimmen die Formeln überein; bei verschiedenem μ *können* sie sich unterscheiden (nicht zwingend bei jeder Wahl der Kontakte).

**Neuer Fund:** [Atlas-Lean #41738, Review vom 17.12.2026, Kommentar von Charles Arnals Review-Agent](https://github.com/facebookresearch/atlas-lean/pull/41738) hat denselben Spaltenindex unabhängig bestätigt, einschließlich des dortigen Zweigruppenbeispiels. Das ist keine menschliche Prüfung. Dort wurde die veröffentlichte Theoremfamilie *als Wunsch-Aussage* formalisiert, nicht der hier behauptete allgemeine Konvergenzsatz. Der PR wurde am 22.12. vom Agenten nachgelesen; er ist keine Vorwegnahme des allgemeinen Beweises. Den Link in die Quellenanmerkung aufnehmen, den Satz „only our reading“ aktualisieren, ausdrücklich zwischen Review-Agent und Mensch unterscheiden. Auch den Wiley-Volltextvergleich in der Checkliste abhaken. Den alten Index nicht als unbelegten Druckfehler bezeichnen, sondern anhand FV⁻¹ belegen.

### K3 – klein, präziser Neuheitsvergleich im Abstract

`formalization.yaml`, Z. 14: Die jetzige Kurzfassung könnte den Eindruck geben, der ursprüngliche Satz mit seiner gedruckten R0-Formel werde wörtlich für alle seine Parameter umfasst. Empfehlenswert: **“For the overlapping parameter range, with the next-generation reproduction number (see the source-index correction in the metadata), the source establishes …”**. Der bekannte Fall lebenslanger Immunität ist nur im Schnitt mit γ+μ>0 erfasst. Der Hauptgewinn bleibt globales Einpendeln ohne beide Zusatzbedingungen aus Theorem 15, bei unterschiedlichen Genesungsraten und gruppenweisen Raten. Das ist die eigentliche Schlagzeile, nicht die Einzelstadt.

### K4 – klein, Lesbarkeit und exakter Umfang

`EXPLAINER.md`, Z. 26–28 und `ChallengeNetworkSAIRS.lean`, Z. 27–30, 116–121: Die Matrix verwendet Anteile, nicht absolute Personenanzahl. Sind N_i die konstanten Gruppengrößen, ist die Zahlmatrix diag(N) K diag(N)⁻¹. Gleicher Spektralradius, also keinerlei mathematische Lücke. Die Erklärung könnte ergänzen: “The equations use population fractions; the corresponding matrix for population counts is diagonally similar and has the same spectral radius.”

`formalization.yaml`, Z. 12 / Explainer: “no solution has waves that go on forever” wird direkt durch die Erklärung abklingender Wellen eingeschränkt. Noch eindeutigere Schlagzeile: **“No non-decaying oscillations are possible under these assumptions.”** Der Satz schließt keine unendlich vielen immer kleineren Schwingungen aus, und er identifiziert keine Ursache beobachteter realer Wellen. Kein praktischer Rat über Impfung oder andere Maßnahmen folgt aus dieser Aussage.

`formalization.yaml`, Z. 16: “the other assumptions follow from R0 > 1” soll ausdrücklich “given nonnegative rates, the remaining two assumptions …” heißen. Dann ist klar: R0 > 1 allein erzwingt nicht Nichtnegativität beliebiger reeller Zahlen. Die ausführliche Quellenanmerkung Z. 55 enthält es bereits korrekt. Unter den genannten beiden strikt positiven Raten und Nichtnegativität folgt aus R0>1 tatsächlich sowohl γ+μ>0 als auch β_A+β_I>0. `EineStadt.lean.txt` enthält diese Ableitung und die Stabilitäts-/Konvergenzübersetzung. Ich habe sie gelesen, nicht selbst kompiliert. Das Original [Conjecture 15, §4.1](https://arxiv.org/html/2109.05122#S4.SS1) betrifft die Stabilität des endemischen Gleichgewichts im Inneren, sofern R0>1. Die vorliegende Aussage umfasst dies für die genannten Raten und darüber hinaus passende Randstarts.

### K5 – klein, Review-Angaben aktualisieren

`EXPLAINER.md`, Z. 143 und `formalization.yaml`, Z. 169–172 sagen, kein anderes Modell habe die Aussagen oder Beweise gelesen. Nach dieser Gegenlese ist das nicht mehr aktuell. Ergänzungsvorschlag: “OpenAI ChatGPT (Dot): independent review of the statements, their translation to the library, the source comparison, metadata and static checks; did not run Lean or independently reconstruct all lower-level proof lemmas.” Kein Mensch wurde dadurch zum mathematischen Reviewer. Die Autoren- und Rollenangaben sonst unverändert lassen.

## 5. Konkurrenz und Literaturstand

| Quelle | Selbst gesehen | Schluss |
|---|---|---|
| Ottaviano–Sensi–Sottile, [Wiley 2023](https://onlinelibrary.wiley.com/doi/full/10.1002/mma.9303) und [Preprint v2](https://arxiv.org/html/2202.02993v2) | relevante Volltextstellen | ältere Teilfälle klar benannt; das offene Problem ist in der Veröffentlichung selbst enthalten |
| Dieselben, [Conjecture 15 (2021)](https://arxiv.org/html/2109.05122) | Originalaussage | Einzelstadt; keine Prioritätsbehauptung erheben |
| [CaseyRDolan #769](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/769), [Atlas #58530](https://github.com/facebookresearch/atlas-lean/pull/58530) | PRs eingesehen, nicht kompiliert | bekannte frühere überlappende Arbeiten. Die detaillierten Scope-Angaben der fünf fremden Beweise habe ich nicht unabhängig Zeile für Zeile geprüft |
| [Atlas #41738](https://github.com/facebookresearch/atlas-lean/pull/41738) | PR und ausführliche Reviews gelesen | veröffentlichte Sätze als Wunsch-Aussage, bestätigt Indexkorrektur; kein allgemeiner Beweis |
| Fan et al. [DOI 10.1142/S1793524518500067](https://doi.org/10.1142/S1793524518500067) | bibliographische Angaben und Zusammenfassung, kein Volltext | SEIRS mit Impfung; Umfang offen. Als möglichen Spezialfall, nicht als ausgeschlossen angeben |
| Thieme [LNM 1017, 608–615](https://link.springer.com/chapter/10.1007/BFb0103284) | Verlagsseite, kein Volltext | Umfang offen; kein unbeschränkter Neuheitsanspruch |
| jüngere Suche nach multi-group SAIRS, vaccination, global stability | Treffer u.a. [stochastisches Modell 2025](https://link.springer.com/article/10.1186/s13662-025-04042-3) | dortige Resultate betreffen ein anderes Modell bzw. lokale Stabilität unter Bedingungen; keine direkte Vorwegnahme identifiziert |

**Urteil zur Priorität:** Keine frühere vollständige Lösung des behaupteten allgemeinen Netzsatzes in den heute eingesehenen Quellen gefunden. Kein lückenloser Prioritätsnachweis. Fan/Thieme als offene Literaturstellen beibehalten; sie betreffen nach dem bisherigen Kenntnisstand jedenfalls nicht automatisch zwei infektiöse Stadien mit verschiedenen Kontaktmatrizen. Die bekannten Einzelstadt-Beweise sowie die beiden überlappenden Netzarbeiten bleiben genannt. Der Titel **“The epidemic threshold and global stability of a multi-group SAIRS model with vaccination and waning immunity”** ist klar und fachüblich; ich würde ihn behalten. Der Abstract ist insgesamt präzise, mit K3/K4 als kleinen Verbesserungen.

## 6. Palomar und technische Prüfungen

Gegen [How to submit](https://palomar-registry.org/how-to-submit) und [Submission standard](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) geprüft:

- 267 versionierte `.lean`-Dateien, keine fehlenden Modulheader, keine Lean-Symlinks, Maximalgröße 1213 Zeilen (`WaveData7.lean`), also unter der 10.000-Zeilen-Grenze. Checkout ohne `.git` ungefähr 20 MiB, unter 500 MiB.
- Challenge: 234 physische Zeilen, 13.370 Bytes, nur Mathlib-Import. Unter den bevorzugten 300 Zeilen / 32 KiB und den absoluten Grenzen. Solution 21.443 Bytes. Root-Lizenz Apache 2.0; festgelegtes Lakefile und Manifest; Toolchain 4.37.1.
- `python3 -I lean/scripts/source_check.py lean`: Exitcode 0. `--targets lean comparator-network-sairs.json` nennt genau `NetworkSAIRS.solutions`, `NetworkSAIRS.extinction`, `NetworkSAIRS.convergence`. Separater Textvergleich der drei Signaturen: 3/3 gleich; Vergleich der gemeinsamen Modelldefinitionen: gleich. Das ist **nicht** der Lean-Comparator.
- Comparator-Konfiguration enthält diese drei Theoreme und ausschließlich propext, Quot.sound, Classical.choice als erlaubte Axiome. Script `compare.sh` fordert explizit positive Verdicts der drei Kernel. GitHub-Workflow setzt getrennte Build- und Verify-Jobs ein. Der externe Leangraph und die Axiomfreiheit der Beweisexporte müssen vom finalen CI-/Palomar-Lauf tatsächlich bestätigt werden.
- YAML lässt sich parsen. Die verlinkte *upstream*-v0.4-Schemadatei meldet zwei Typabweichungen: sie verlangt einfache Strings in `authors` und `responsible_maintainers`, während Palomar ausdrücklich strukturierte Personenfelder einschließlich ORCID unterstützt. Das ist ein Schema-/Editor-Kompatibilitätshinweis, nicht als Ablehnungsgrund durch Palomar festgestellt. Die Personendaten nicht allein deshalb in Strings zurückwandeln; auf der finalen Palomar-Intake-Prüfung validieren. Die eigentliche Metadaten-Pflicht (Titel, Beschreibung, Quellen, Lizenz, Rollen, Automatisierung, Review, Einschränkungen) ist erfüllt.
- Auswahl im Formular: Projektpfad `lean`; Comparator **`lean/comparator-network-sairs.json`**, Metadaten **`palomar-netzsatz/formalization.yaml`**. Nicht den Default `lean/comparator.json` benutzen, der einen anderen Eintrag betrifft. Erst den exakten finalen Titel (Z. 6 der YAML) und Abstract (Z. 8–20) direkt im Repository prüfen; nicht der unvollständigen Formular-Vorschau vertrauen.

**Nicht selbst ausgeführt:** Lean, Lake, Comparator, Kernel-Replay; auf dem frisch ausgewählten Rechner war kein Lean-Toolchain installiert. Der aktuelle GitHub CI-Lauf war nicht abgeschlossen. Kein entsprechender positiver lokaler Prüfstatus wird beansprucht. Die früheren lokalen Lean-Erfolge stehen im Repo und sind dort übernommene Angaben. Keine vollständige unabhängige Neuberechnung aller Lyapunov-Hilfslemmata; keine Prüfung der Volltexte von Fan/Thieme; kein Anspruch auf erschöpfende Priorität.

## 7. Abschlussliste

1. K2 und K3 im Text einarbeiten; K4/K5 präzisieren.
2. #181 und #183 vor #164 mergen; Links im finalen Stand kontrollieren.
3. Beide Lean-CI-Jobs müssen beim tatsächlichen Einreichungscommit erfolgreich sein.
4. Titel und Abstract aus finaler YAML lesen, dann den vollen SHA mit den drei oben genannten Pfaden auf Palomar eintragen. Keine Änderung der eigentlichen Theoreme vorgeschlagen.

Modell: OpenAI ChatGPT (Dot; genaue Modellversion nicht verifiziert).

**Nachtrag während der Prüfung:** PR #164 ist auf `cb61915be0e957cea4763aa2d086b3b5e0447c05` weitergegangen. GitHub-Commitvergleich: nur drei Zeilen in formalization.yaml und eine in CHECKLISTE.md geändert, keine Lean-Änderung. Die Änderungen (Zuordnung der beiden fremden Daten, abklingende Wellen „not excluded“, zusätzliche Abstract-Gegenlese) habe ich gelesen. Das Urteil und K1–K5 bleiben anwendbar; K4 ist teilweise präzisiert. Neuer CI-Lauf [566](https://github.com/Justus42/sirs-global-stability/actions/runs/51527378157), beim Abruf queued. Die Prüfung der 267 Lean-Dateien und der statische Quelltextvergleich beziehen sich auf den vorherigen SHA, sind durch die reine Textänderung nicht betroffen.
