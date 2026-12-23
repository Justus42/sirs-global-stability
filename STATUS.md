# Status

Eine Bildschirmseite. Führt der Koordinator. Stand 23.12.2026, Runde 8 von 12. Die Kriterien aller Stufen bis 4 sind seit Runde 3 erfüllt.

**Vorgeschlagene Kernergebnisse** (von Justus noch nicht bestätigt), in Lean bewiesen und geprüft, soweit nicht anders vermerkt:

1. **Der gemeinsame Hauptsatz:** Das ganze Schwellenverhalten gilt in einem Netzmodell mit Geburten, drei Sterberaten, Impfung und Sättigung zugleich. Die Vermutung von Gatti und Como ist darin enthalten.
   Seit Runde 7 auch mit beliebigen Sterberaten. Dass bei R0 > 1 jeder Verlauf ins Gleichgewicht läuft, ist dann unter einer Zusatzbedingung bewiesen: Es genügt zum Beispiel, dass Empfängliche höchstens doppelt so schnell sterben wie Infizierte und Immune und nicht sehr schnell geimpft wird.
   **Ganz ohne Bedingung ist das falsch**, seit Runde 8 auch in Lean bewiesen und geprüft: In einem Netz aus 400 Städten mit medizinisch sinnlos extremen Raten gibt es einen Verlauf mit Infektion, der nie zur Ruhe kommt. Geprüft hat das bisher nur dasselbe KI-Modell. Ob trotzdem **fast jeder** Verlauf ins Gleichgewicht läuft, ist offen.
2. **Die Grenze bei den Immunstufen:** Mit zwei Stufen gilt der Satz in jedem Netz (ohne Geburten). Mit drei Stufen ist er im Allgemeinen falsch, schon in einer Stadt.
   **Für eine Stadt ist diese Grenze laut Literatur seit Langem bekannt** (Beleg: eine Arbeit von 1999, von nur einer KI-Sitzung als ausgelesener Text gelesen). Neu sein könnte nur die Aussage für Netze: Zwei Stufen reichen auch bei beliebig vielen verbundenen Städten.
3. **Vermutung 15** (Ottaviano, Sensi, Sottile, arXiv 2109.05122), neu in Runde 7: In einer Stadt mit Impfung und zwei ansteckenden Stadien läuft bei R0 > 1 jeder Verlauf mit Infektion in das eine Gleichgewicht, auch bei lebenslanger Immunität.
   Vorausgesetzt ist, dass man beide Stadien auch verlässt (α > 0, γ + μ > 0). Bis zum 23.12. fanden wir keine frühere Lösung, belegt ist die Neuheit nicht.

„Schwellenverhalten“ heißt: Bei R0 ≤ 1 stirbt die Infektion aus. Bei R0 > 1 gibt es genau ein Gleichgewicht mit Infektion, es ist stabil, und jede Lösung, die mit Infektion startet, läuft dorthin.

## In Lean bewiesen und geprüft

| Modell, beliebig viele Städte, wo nicht anders genannt | Lean, Ordner `lean/SIRS/` | Klartext | Prüfung |
|---|---|---|---|
| **Gemeinsamer Hauptsatz** | `Unified/` | `verallgemeinerung/HAUPTSATZ_LEAN.md` | `pr-071` |
| **Hauptsatz mit beliebigen Sterberaten**, alle Verläufe nur unter Bedingung (Z) oder (B) | `Unordered/` | `verallgemeinerung/ohne-ordnung/LEAN.md` | `pr-126`, engere Fassung `pr-114` |
| **Gegenbeispiel ohne Bedingung**, 400 Städte | `Unordered/Counterexample/` | `verallgemeinerung/ohne-ordnung/grenzuebergang/BEWEIS.md`, `zertifikat/ZERTIFIKAT.md` | `pr-146`, Teile `pr-140`, `pr-140-lean` |
| **Vermutung 15**, eine Stadt | `VaccinatedStages/` | `verallgemeinerung/vermutung-15-ganz-lean/LEAN.md` | `pr-125`, Teilfall `pr-113` |
| **Zwei Immunstufen**, dazu Gegenbeispiel mit drei Stufen | `ImmuneStages/` | `verallgemeinerung/IMMUNSTUFEN_LEAN.md` | `pr-062` |
| Zwei ansteckende Stadien (κ ≤ γ), dazu Gegenbeispiel mit drei Stadien | `TwoStage/` | `verallgemeinerung/LEAN.md` | `pr-048` |
| Beliebig viele Infektionsstadien, gleiche Genesungsrate in allen Stadien einer Stadt | `Stages/` | `verallgemeinerung/STADIEN_LEAN.md` | `pr-054` |
| Grundmodell; mit Geburten; mit Latenzzeit | `Threshold/`, `Demography/`, `Latency/` | `stufe4/schwellensatz/LEAN.md`, `erweiterung/LEAN.md` | `pr-034`, `pr-037`, `pr-037-latenzzeit` |

- Die genauen Voraussetzungen stehen im Klartext. Beim gemeinsamen Hauptsatz (`Unified/`) sterben Empfängliche höchstens so schnell wie Infizierte und Immune. Wo schneller geimpft als genesen wird, sterben Immune zudem höchstens so schnell wie Infizierte.
- Die Gegenbeispiele mit drei Stufen oder Stadien zeigen in Lean nur, dass das Gleichgewicht nicht stabil ist. Beim Gegenbeispiel mit 400 Städten ist es umgekehrt: Das Gleichgewicht ist stabil, aber mindestens ein Verlauf läuft gegen keinen Zustand. Wie viele Starts das tun, sagt der Satz nicht.
- Ältere Sonderfälle und Bausteine: `pr-002`, `pr-009`, `pr-010`, `pr-013`, `pr-014`, `pr-019`, `pr-026`.

## Dasselbe Gegenbeispiel, außerhalb von Lean

**Satz G** (`verallgemeinerung/ohne-ordnung/gegenbeispiel/SATZ.md`, `pr-135`), geprüft: gleicher Ring, andere Raten, dazu eine periodische Welle. Beweis von Hand, gestützt auf zwei unabhängig geschriebene Programme mit Fehlerschranken. Ein milderes Beispiel mit 800 Städten ist nur numerisch bestätigt (`pr-135-numerik`). Dort ist die Welle instabil: Nach jeder gerechneten Störung lief alles ins Gleichgewicht.
Dass eine Infektion trotz stabilen Gleichgewichts dauerhaft schwingen kann, ist für eine Bevölkerung mit anderem Modell schon bekannt (2025, numerisch, `pr-137`).

## Von Hand bewiesen und gegengelesen, Status „behauptet“

Kein Prüfer fand einen Fehler, der einen Kernbeweis umwirft. Ohne Lean gilt das nach Protokoll nicht als geprüft. Ordner in `verallgemeinerung/`, wo nicht anders genannt.

- **Infektionsverläufe** (`infektionsverlauf`, `pr-046`), **Immunstufen** mit der genauen Grenze für eine Stadt (`immunstufen`, `pr-047`), **Sättigung** mit schwächeren Bedingungen (`saettigung`, `pr-052`).
- **Geschwindigkeit** des Einpendelns (`geschwindigkeit`, `pr-055`), **Impfung** (`impfung`, `pr-056`), **Todesfälle** durch die Krankheit (`todesfaelle`, `pr-057`), Hauptsatz unter schwächerer Bedingung (`hauptsatz`, `hauptsatz-handbeweis`, `pr-093-handbeweis`).
- **Impfung mit zwei ansteckenden Stadien in mehreren Städten**, neu in Runde 7 (`impfung-netz`, `pr-123`): zum Teil bewiesen. Hält die Immunität deutlich länger als die Infektion, reicht es im üblichen Fall, wenn mindestens halb so schnell geimpft wird, wie sie verloren geht.
- **Hauptsatz für eine Stadt mit beliebigen Sterberaten**, ohne Zusatzbedingung (`literatur/2026-12-23_volltexte-huang-thieme.md`, Abschnitt 4, `pr-111`). Die Methode dahinter ist bekannt.
- Handbeweise zu den neuen Lean-Sätzen: `ohne-ordnung` (`pr-102`, `pr-121`), `vermutung-15-ganz` (`pr-117`).
- **Aus Runde 6, für Netze:**
  - **Frage von Tang, Teng und Jiang** (2015), bei gleichen Sterberaten bejaht (`allgemeines-f`, `pr-089`). **Todesfälle bei Ansteckung nach Anteil** (`todesfaelle-anteil`, `pr-090`), für eine Stadt sehr wahrscheinlich seit 2004 bekannt.
  - **Frage von Li u. a.** (2026, `gruppengroesse`, `pr-099`): ohne Todesfälle durch die Krankheit ja, mit ihnen im Allgemeinen nein. Exakte Gegenbeispiele, eines davon gegen Theorem 2 der Arbeit. Der Effekt dahinter ist im Grundsatz seit 1989 bekannt.
    Ausdrückliche Bedingungen an die Todesraten, bei Kontakten nur nach Gruppengröße (`gruppengroesse-todesraten`, `pr-108`): Bei gleichen Raten in allen Gruppen ist das Gleichgewicht bei jeder Todesrate eindeutig und stabil. Für jeden Verlauf ist die Schranke zu streng, um praktisch etwas zu sagen.
- Ansteckung schon im ersten Stadium (`erweiterung/SATZ.md`, Modell C, `pr-035`) und zwei Handbeweise der Vermutung (`pr-023`, `pr-024`).

## Offen

- **Hauptsatz bei beliebigen Sterberaten, R0 > 1, mehrere Städte:** Offen ist, wo zwischen (Z), (B) und den extremen Raten des Gegenbeispiels die Grenze liegt und ob fast jeder Verlauf ins Gleichgewicht läuft.
- **Mehrere Städte mit Impfung und zwei Stadien:** langsame Impfung, vor allem bei Latenzzeit, und Restfälle mit κ > γ. Außerdem: zwei Immunstufen mit Geburten.
- **Neuheit ist für kein Ergebnis belegt** (`literatur/2026-12-22_kernergebnisse.md`). Der Hauptsatz ist für eine Stadt teilweise bekannt. Für Netze fanden wir nur Sätze unter Zusatzbedingungen.
  Im Volltext ungelesen und möglicherweise vorwegnehmend, zum Hauptsatz: Luo u. a. 2021 (wichtigste Lücke), Lahrouz u. a. 2012, Fan u. a. 2018 (auch zu Impfung in mehreren Städten), Muroya u. a. 2015, Yang u. a. 2017. Zu Vermutung 15 nur in Auszügen gelesen: Essak und Boukanjime 2023, Li, Chen und Zhang 2024. Zu Runde 6: Hethcote und Thieme 1985, Thieme 1985 (`2026-12-22_gruppengroesse.md`, `2026-12-22_ohne-ordnung.md`).
  Teile sind bekannt, etwa die Funktion für die Immunen bei einer Population und Wellen durch viele Stufen.
- **Kein Mathematiker hat etwas davon gelesen.** Beweise, Prüfungen und Texte stammen von KI. Verfasser und Prüfer sind dasselbe Modell (Claude Opus 5.6) und können dieselben blinden Flecken haben.
- **Palomar:** Eingereicht ist nichts, das kann nur Justus. Die Grundfassung (Pull Request 93) ist auf `main`. Seit dem 23.12. sind zwei Einträge geplant:
  **Eintrag 2**, Vermutung 15 (Pull Request 128, 144, 147 und 152, `pr-128`), ist einreichfertig am Commit `8624fd51a1c9712e2ee529c13a3f6198f68f66aa`, beide GitHub-Prüfungen sind dort grün.
  **Eintrag 1**, viele Städte (Pull Request 129, `pr-129`), bekommt das Gegenbeispiel als zehnten Satz. Die neue Fassung ist gelesen (Pull Request 150, `palomar-eintrag1-gegenbeispiel`), aber noch nicht auf `main`. Es fehlt die Gegenlese des neuen Satzes durch ein fremdes Modell.
  Dot las den neuen Satz samt Handbeweis (`gegenlesen-dot-2`) und Vermutung 15 (`gegenlesen-dot-vermutung-15`), ohne Lean-Lauf. Eine kleine Lücke im Handbeweis zu Eintrag 1 ist geschlossen, der Lean-Beweis war nicht betroffen. Gemini las jeweils nur die Metadaten.
  Dot (ChatGPT) las die acht Aussagen und Texte der Grundfassung (`gegenlesen-dot`), Gemini 4 Neon nur Titel und Abstract (`gegenlesen-gemini`). Beide verlangten nur Änderungen am Text, sie sind eingearbeitet.
  GPT 6.2 Sol las die acht Lean-Aussagen (`gegenlesen-gpt`) und den Handbeweis des Hauptsatzes (`gegenlesen-hauptsatz`), **nicht** die Lean-Beweise und nicht die übrigen Handbeweise. Lean lief dort nicht. Justus hat diesem Umfang für Abschnitt 8 des Protokolls zugestimmt.
