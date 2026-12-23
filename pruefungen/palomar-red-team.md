# Red Team: Angriff auf das Palomar-Paket (Pull Request 93)

Angegriffener Stand: `ff419f6b9386ade22e19977782b00e7913590242`. Datum: 22.12.2026. Prüfer: Claude Opus 5.6, frische Sitzung, am Paket nicht beteiligt.
Rolle: skeptischer Gutachter, der das Paket zu Fall bringen will. Am Paket ist nichts geändert, bei Palomar ist nichts eingereicht und kein Testlauf gestartet.

## Urteil

**Ich habe das Paket nicht zu Fall gebracht. Kein Befund verhindert die Einreichung.** An den acht Lean-Aussagen und ihren Beweisen habe ich keinen Fehler gefunden.

**Vier Punkte sollten vorher behoben werden (B1 bis B4), alle in Texten.** Das größte Risiko ist nicht die Mathematik, sondern die Frage, ob der Text einem Gutachter zeigt, warum das Ergebnis mehr ist als bekannte Bausteine zusammengesetzt (B1).

| Nr. | Befund | Schwere |
|---|---|---|
| B1 | Text sagt nicht, für wen das Ergebnis wichtig ist und was über die bekannten Bausteine hinausgeht | **vorher beheben** |
| B2 | Li, Wang, Jin, Yan, Zhao 2026 fehlt, obwohl das Projekt die Arbeit gelesen hat | **vorher beheben** |
| B3 | „Fixes only the unit“ verschweigt eine echte Voraussetzung an die Sättigungskurve | **vorher beheben** |
| B4 | `ff419f6` verweist auf zwei Berichte, die dort fehlen. Einzureichen ist erst der Merge-Commit | **vorher beheben**, erledigt sich mit dem Merge |
| H1 bis H9 | siehe unten | nur Hinweis |

## Vorher beheben

### B1. Bedeutung und eigener Beitrag stehen nicht im Text

**Beleg, Regel.** Palomar bewertet „notability“ mit 1 bis 5. Unter 4 wird immer abgelehnt, und die übrigen Prüfungen laufen dann gar nicht erst. Für 4 braucht es „plausibly paper-worthy, with a specifically identified credible research audience“
(`CONTRIBUTING.md` in PalomarPolicy, Stand `c5f30d3`, Zeilen 1001 und 1035 bis 1052). Neuheit wird ausdrücklich nicht verlangt (`prompts/04-literature-notability.md`). Diese Prüfung kommt gleich nach der Einordnung und läuft ohne Netz, der Gutachter sieht also vor allem, was das Paket ihm sagt.

**Beleg, Paket.** `EXPLAINER.md` sagt an getrennten Stellen: Die Glieder G(x), G(y) und die Gewichte c sind bekannte Technik, G(z) ist für eine Population bekannt, für eine Population sind entsprechende Sätze bekannt, das Beispiel mit drei Stufen ist seit 1981 bekannt,
Neuheit unbekannt, Luo u. a. 2021 „may anticipate our main theorem, in whole or in part“. Das ist ehrlich. Es fehlt aber die Gegenseite. Nirgends steht, **welches Fachgebiet** das braucht und **warum das Zusammensetzen nicht von selbst geht**. „This inequality is the hardest step“ ist der einzige Satz dazu, ohne Begründung.

**Vorschlag.** Ein kurzer Absatz im `EXPLAINER.md`, der Kern davon auch in der `description`:

- Zielgruppe: mathematische Epidemiologie und Dynamik auf Netzen, globale Stabilität von Mehrgruppenmodellen. Belege für das Interesse: Lin und So 1993, Tang, Teng und Jiang 2015, Gatti und Como 2026, dazu B2. Alle nennen eine solche Frage offen.
- Was nicht aus den Bausteinen folgt: Im Hauptmodell reichen die drei Glieder je Stadt nicht mehr. Nötig ist ein viertes, G(x + y + t·z), und je Stadt eine Ungleichung mit eigener Wahl von t, w, κ (`EXPLAINER.md`, „The main model“).
- Beim einfachen Modell ehrlich bleiben: Dort ist V eine Zusammensetzung bekannter Glieder. Das darf dastehen, der Beitrag ist dann das Schließen der Vermutung.

### B2. Eine einschlägige Arbeit aus 2026 fehlt

**Stelle.** `EXPLAINER.md` (Tabelle, „Is any of this new?“, References), `formalization.yaml` (`sources`, 22 Einträge), `Challenge.lean` („What was known“).

**Beleg.** S. Li, Y. Wang, Z. Jin, X. Yan, X. Zhao, „Analysis of a multigroup SIRS model with structured mixing and disease-induced mortality factor“, J. Appl. Math. Comput. 72 (2026), Art. 212, doi 10.1007/s12190-026-02864-2. Ich habe den Schluss im Volltext gelesen:
Globale Stabilität bei mehreren Gruppen nur ohne Tod durch die Krankheit und nur unter einer Zusatzbedingung. Ob es ohne sie gilt, „is an unsolved problem“. Das Projekt hat die Arbeit gelesen (`literatur/2026-12-22_volltexte-li-tang.md`) und die Aufnahme dort freigestellt.

**Warum es zählt.** Es ist die jüngste Mehrgruppen-Arbeit zu SIRS, die wir kennen. Ein Fachgutachter kennt sie womöglich, und das öffentliche Repo zeigt, dass sie bekannt war. Sie schadet uns nicht, sie belegt das Interesse.

**Vorsicht beim Einarbeiten.** Nicht schreiben, der Hauptsatz löse deren Frage. Dort hängt die Ansteckung über die Mischung von den schwankenden Gruppengrößen ab. Unser Satz trifft laut Literaturnotiz nur das Grenzsystem mit schon konstanten Größen.

### B3. Eine Voraussetzung an die Sättigungskurve wird kleingeredet

**Stellen.** `Challenge.lean`, Zeilen 179 bis 184 („`slope` only fixes the unit“, „for `y ≥ 0` it follows from the other conditions“), und `EXPLAINER.md`, Zeilen 58 bis 60 („The last condition only fixes the unit of *W*“).

**Problem.** „g(y)/y geht gegen 1“ tut zweierlei: Es legt die Einheit fest **und** verlangt, dass die Anfangssteigung endlich und nicht null ist. Beide Sätze zusammen sagen dem Leser, es bleibe keine echte Einschränkung übrig. Das stimmt nicht.

**Beleg.** g(y) = √y beginnt bei 0, fällt nie, und g(y)/y steigt nie. Trotzdem ist es ausgeschlossen, und keine Wahl der Einheit hilft, denn g(y)/y wächst nahe 0 über alle Grenzen. In Lean geprüft: [`definitions.lean.txt`](code/palomar-red-team/definitions.lean.txt), Teil 1.
Die Lipschitz-Bedingung folgt ebenfalls nur mit Hilfe von `slope`. Die Aussage in Lean ist richtig, nur die Erklärung ist es nicht ganz.

**Vorschlag.** „The last condition says that the initial slope is finite and positive; that it equals 1 only fixes the unit of *W*. Curves such as √y are excluded.“ Entsprechend im Kommentar zu `IsSaturating`. Die Kurzfassung und die `description` nennen „Steigung 1“ ohne diesen Zusatz, dort ist nichts falsch.

**Herkunft.** Die Formulierung geht auf einen Vorschlag aus `pr-036.md` (T1) zurück. Dort war √y als Gegenbeispiel genannt, der vorgeschlagene Satz hat es wieder verdeckt.

### B4. Einzureichen ist der Merge-Commit, nicht `ff419f6`

`formalization.yaml` (Zeile 315) nennt `pruefungen/pr-093.md`, `hauptsatz/SATZ.md` nennt `pr-093-handbeweis.md`. Beide liegen auf `main`, nicht auf dem Zweig. Ich habe den Merge mit `main` (`c4105cf`) ohne Konflikt durchgerechnet: Dort sind alle Berichte vorhanden, die beide Dateien nennen.
Also erst mergen, dann den Merge-Commit einreichen, und die GitHub-Prüfungen müssen an genau diesem Commit grün sein. Das war schon so geplant.

## Wahrscheinlichster Ablehnungsgrund

**Zu niedrige „notability“**, siehe B1. Ein strenger Gutachter schreibt etwa: „Assembles known Lyapunov terms and known graph weights; the authors do not know whether it is new and do not say who needs it.“ Das ist meine Einschätzung, keine Vorhersage.

**An zweiter Stelle:** die Länge. `Challenge.lean` hat 822 Zeilen und 36,8 KiB, erlaubt sind 1.000 und 100 KiB, ab 300 Zeilen oder 32 KiB gibt es eine automatische Warnung (`CONTRIBUTING.md`, Zeilen 274 bis 277). Acht Sätze über fünf Modelle verteilen die Aufmerksamkeit.
Kürzen halte ich nicht für nötig. Falls doch, kosten `threshold_stages` und `threshold_two_stages` am meisten Platz und tragen am wenigsten zur Hauptfrage bei.

## Unangenehmste Frage eines Fachmanns

> Für eine Stadt ist die Funktion mit G(I) und G(R) seit d'Onofrio, Manfredi und Salinelli 2019 bekannt. Guo, Li und Shuai haben 2006 gezeigt, wie man solche Funktionen auf Netze hebt. Was haben Sie außer dem Einsetzen getan? Und warum haben Sie Luo u. a. 2021 nicht gelesen, bevor Sie einreichen?

**Was das Paket heute antwortet:** auf den ersten Teil fast nichts (B1), auf den zweiten ehrlich „Volltext nicht bekommen“.

**Was sich antworten ließe,** nach `literatur/2026-12-22_fremdberichte.md` und dem Beweis, von mir nicht unabhängig bewiesen: Die Funktion von 2019 hat kein Glied für die Empfänglichen, die Netzgewichte brauchen aber eines. Und mit drei Sterberaten und Impfung kommt das Glied G(x + y + t·z) dazu, das in den gelesenen Arbeiten nicht vorkommt.

**Zusatzfrage:** Warum braucht der Hauptsatz eine Ordnung der Sterberaten, wenn Tang, Teng und Abdurahman 2017 für eine Stadt keine brauchen? Die Notiz in `formalization.yaml` sagt das offen, die Tabelle im `EXPLAINER.md` nicht. Dort liest sich „Main model, one city … contained in `threshold`“, als sei unser Satz durchweg stärker.
Ein Halbsatz genügt: „without any order of the death rates, which our theorem needs“.

## Nur Hinweise

- **H1, Beweisbeschreibung, Voraussetzung 3.** `EXPLAINER.md`, Zeilen 161 und 162, nennt sie nur beim Fall R0 > 1. In Lean wird sie auch bei R0 ≤ 1 gebraucht (`lean/SIRS/Unified/Extinction.lean`, `exists_rate`). Ein Satz bei „Why it is true for R₀ ≤ 1“ genügt.
- **H2, Beweisbeschreibung, Stadien.** Zu `threshold_two_stages` und `threshold_immune_stages` steht keine Beweisidee. Bei zwei Infektionsstadien hat V ein zusätzliches Glied `mixLog` (`lean/SIRS/TwoStage/LyapunovV.lean`). Je ein Satz würde die Lücke schließen.
- **H3, „What it means for real epidemics“.** „nor … deaths or saturation can keep an epidemic swinging“ gilt nur unter den Voraussetzungen. „Within the main model“ deckt das knapp, „under the assumptions above“ wäre klarer. In der Kurzfassung ebenso bei „entscheidet allein R0“.
- **H4, R0 = 152/133 ist 8/7.** In `Challenge.lean` (Kommentar zum Beispiel), `EXPLAINER.md` und Kurzfassung. Ein Leser fragt sonst, warum der Bruch ungekürzt ist.
- **H5, Autorennamen.** `formalization.yaml`, Zeilen 156 und 183: „Nyamoradi, Allali, Ahmad“ und „Thieme“ ohne Vornamen, ebenso in den References. Laut Titelseite: Nemat Nyamoradi, Karam Allali, Bashir Ahmad.
- **H6, Liu, Ding, Guo, Zheng 2024** (doi 10.11948/20230376). Die eigene Notiz `literatur/2026-12-22_fremdberichte.md`, Abschnitt 5, führt die Arbeit unter „Zu zitieren“. Sie fehlt. Dort kommt G(R) mit Rückfall vor, für eine Population.
- **H7, `CHECKLISTE.md`.** Fremde sehen darin „Größtes Risiko bei der Begutachtung“ und „Was gute Einträge machen“. Das ist nicht unehrlich, liest sich aber wie Strategie. Außerdem steht noch offen, ob Justus den Umfang der Gegenlese billigt. Das ist im Projektchat inzwischen beantwortet.
- **H8, `README.md`.** „This repository tries to prove or refute that conjecture“ steht direkt über „contains complete Lean 4 proofs“. Der erste Satz ist überholt.
- **H9, Form der Autoren.** `authors` mit `name`, `github`, `orcid` ist die ältere Schreibweise. Sie wird laut `CONTRIBUTING.md` weiter angenommen.

## Angegriffen und nicht zu Fall gebracht

**Aussagen.**

- **Leere und triviale Fälle.** Ohne Städte ist R0 = 0, das steht offen im Text. Eine Stadt mit W = 0 ist durch `IsIrreducible` ausgeschlossen, auch das ist gesagt. Beides in Lean nachgeprüft.
- **Unerfüllbare Voraussetzungen.** Nein. Für alle Modelle liegen in der Bibliothek Beispiele mit R0 ≤ 1 und R0 > 1.
- **Ersatzwerte in Lean** (Teilen durch 0, `log 0`, Matrixinverse, Spektralradius). Kein Fall gefunden, in dem einer die Aussage verändert. Die Matrixinverse in `threshold_stages` ist unter den Voraussetzungen echt.
- **`StableIn`, `StrictLyapunov`, `ThresholdLaw`, zulässige Zustände.** Sagen, was der Klartext sagt. Die Gewichte in V hängen nicht vom Start ab.
- **Zahlenprobe mit eigenem Programm.** 331 zufällige Netze mit 1 bis 4 Städten, je drei Starts, mit Geburten, drei Sterberaten, Impfung, vier Sättigungskurven, offenen und geschlossenen Städten: kein Widerspruch zum Hauptsatz. Das ist ein Hinweis, kein Beleg.
- **Formel für V' im `EXPLAINER.md`.** An 300 Zufallsfällen gegen die direkte Ableitung, größte Abweichung 5·10⁻¹⁶.
- **Beispiel mit drei Stufen.** Einziges Gleichgewicht mit Infektion exakt bestimmt (y = 1/3200), Eigenwerte 0,00206 ± 2,567 i, also instabil.

**Beweise.** Lean und Mathlib v4.37.1, am Kopf `ff419f6`, in einer eigenen Kopie:

- `lake build SIRS Challenge Solution`: gebaut.
- `scripts/check.sh compare`, ohne vorhandene Baudateien: **COMPARISON PASSED**. Lean, nanoda und con-ron nehmen alle acht Sätze an, alle Kontrollen werden abgelehnt.
- `#print axioms` für alle acht Sätze: nur `propext`, `Classical.choice`, `Quot.sound`.
- Kein `sorry`, `native_decide`, `axiom`, `implemented_by`, `extern` oder eigenes Makro in `lean/SIRS` und `Solution.lean`. Die acht `sorry` in `Challenge.lean` verlangt das Format.
- Beide GitHub-Prüfungen am Kopf: grün ([Lauf 51162736832](https://github.com/Justus42/sirs-global-stability/actions/runs/51162736832)).

**Palomar-Regeln am Original** (PalomarPolicy `c5f30d3`, PalomarTemplate `40509cb`, How to submit). Erfüllt: `module` in jeder `.lean`-Datei des Repos, Größen, eine Lizenzdatei, keine Submodule, kein LFS, keine Baudateien, Versionsfenster, Metadatenfelder, Klassifikationscodes, Prüfziffer der ORCID.
`related_formalizations: []` ist nach den Registerlisten zu MSC 92D30, 34D23 und 37N25 vertretbar, ein SIRS-Eintrag ist nicht dabei.

**Behauptungen.**

- **Gatti und Como.** Lemma 1, Corollary 1, Theoreme 2 und 3, Vermutung und Proposition 2 an v2 verglichen: richtig wiedergegeben. Eine v3 gibt es auf arXiv nicht, einen Beweis der Vermutung habe ich dort nicht gefunden.
- **Lin und So 1993, Tang, Teng und Jiang 2015, Tang, Teng und Abdurahman 2017, Ottaviano u. a. (Theorem 15):** im Volltext nachgesehen, die Angaben stimmen.
- **KI-Anteil und Prüfungen.** Keine Übertreibung gefunden. Dass kein Mathematiker gelesen hat und was GPT 6.2 Sol nicht gelesen hat, steht klar da. „About 12 hours“ passt zu den Commits. Die beiden GPT-Berichte decken, was über sie gesagt wird.

## Nicht geprüft

- **Palomars eigene Prüfskripte.** Sie auszuführen hat die Umgebung hier nicht erlaubt. Ich habe die dokumentierten Regeln mit eigenem Programm nachgeprüft ([`metadata.py`](code/palomar-red-team/metadata.py)). Offen bleiben die Lizenzerkennung, der Abgleich mit dem ORCID-Verzeichnis und die Darstellung der Aussagedatei als Webseite (höchstens 8 MiB je Datei).
- **Das Protokoll auf `submit.palomar-registry.org`.** Von hier gesperrt.
- **Im Original nicht gelesen:** Luo u. a. 2021, Thieme und van den Driessche 1999, Hethcote u. a. 1981, Lahrouz u. a. 2012, Fan u. a. 2018, die Druckfassung von d'Onofrio u. a. 2019 (nur die Vorabfassung).
- **Die Beweise in `lean/SIRS/`** habe ich nur an einzelnen Stellen gelesen. Dafür stehen die Kernel.
- `scripts/check.sh verify` habe ich nicht selbst laufen lassen, am Kopf lief es auf GitHub.

## Abgleich mit den früheren Berichten

Danach gelesen: `pr-036`, `pr-087`, `pr-093`, `pr-093-handbeweis` (Anfang), die Köpfe beider GPT-Berichte. **Einschränkung:** Den Anfang von `gegenlesen-gpt.md` und den Kopf von `gegenlesen-hauptsatz.md` hatte ich schon vor dem Abschluss meiner Liste gesehen, um die Prüfangaben zu kontrollieren. Die Befunde zu den Aussagen standen da schon.

- Kein Widerspruch in den Ergebnissen. Formel für V', Eigenwerte und Axiome sind unabhängig gleich herausgekommen.
- B1, B2 und H1 bis H3 stehen in keinem der gelesenen Berichte. B3 berichtigt einen Vorschlag aus `pr-036`. H9 steht schon in `pr-087`.

## Selbst nachrechnen

- `python3 pruefungen/code/palomar-red-team/numerics.py` (rund 40 Sekunden).
- `python3 pruefungen/code/palomar-red-team/metadata.py <dieses Repo> <Klon von PalomarSubmission>`, nur lesend.
- In `lean/`, nach `lake build Challenge`: `lake env lean ../pruefungen/code/palomar-red-team/definitions.lean.txt`.
