# Status

Eine Bildschirmseite. Führt der Koordinator. Stand 23.12.2026, Runde 6 von 12 ist beendet. Die Kriterien aller Stufen bis 4 sind seit Runde 3 erfüllt.

**Vorgeschlagene Kernergebnisse** (von Justus noch nicht bestätigt), beide in Lean bewiesen und geprüft:

1. **Der gemeinsame Hauptsatz:** Das ganze Schwellenverhalten gilt in einem Netzmodell mit Geburten, drei Sterberaten, Impfung und Sättigung zugleich. Die Vermutung von Gatti und Como ist darin enthalten.
2. **Die Grenze bei den Immunstufen:** Mit zwei Stufen gilt der Satz in jedem Netz (ohne Geburten). Mit drei Stufen ist er im Allgemeinen falsch, schon in einer Stadt.
   **Für eine Stadt ist diese Grenze laut Literatur seit Langem bekannt** (Beleg: eine Arbeit von 1999, von nur einer KI-Sitzung als ausgelesener Text gelesen). Neu sein könnte nur die Aussage für Netze: Zwei Stufen reichen auch bei beliebig vielen verbundenen Städten.

„Schwellenverhalten“ heißt: Bei R0 ≤ 1 stirbt die Infektion aus. Bei R0 > 1 gibt es genau ein Gleichgewicht mit Infektion, es ist stabil, und jede Lösung, die mit Infektion startet, läuft dorthin.

## In Lean bewiesen und geprüft

| Modell, beliebig viele Städte | Lean, Ordner `lean/SIRS/` | Klartext | Prüfung |
|---|---|---|---|
| **Gemeinsamer Hauptsatz** | `Unified/` | `verallgemeinerung/HAUPTSATZ_LEAN.md` | `pr-071` |
| **Zwei Immunstufen**, dazu Gegenbeispiel mit drei Stufen | `ImmuneStages/` | `verallgemeinerung/IMMUNSTUFEN_LEAN.md` | `pr-062` |
| Zwei ansteckende Stadien (κ ≤ γ), dazu Gegenbeispiel mit drei Stadien | `TwoStage/` | `verallgemeinerung/LEAN.md` | `pr-048` |
| Beliebig viele Infektionsstadien, gleiche Genesungsrate in allen Stadien einer Stadt | `Stages/` | `verallgemeinerung/STADIEN_LEAN.md` | `pr-054` |
| Grundmodell; mit Geburten; mit Latenzzeit | `Threshold/`, `Demography/`, `Latency/` | `stufe4/schwellensatz/LEAN.md`, `erweiterung/LEAN.md` | `pr-034`, `pr-037`, `pr-037-latenzzeit` |

- Die genauen Voraussetzungen stehen im Klartext. Beim Hauptsatz sterben Empfängliche höchstens so schnell wie Infizierte und Immune. Wo schneller geimpft als genesen wird, sterben Immune zudem höchstens so schnell wie Infizierte.
- Die Gegenbeispiele zeigen in Lean nur, dass das Gleichgewicht nicht stabil ist. Dauerhafte Wellen sind dort nicht bewiesen.
- Ältere Sonderfälle und Bausteine: `pr-002`, `pr-009`, `pr-010`, `pr-013`, `pr-014`, `pr-019`, `pr-026`.

## Von Hand bewiesen und gegengelesen, Status „behauptet“

Kein Prüfer fand einen Fehler, der einen Kernbeweis umwirft. Ohne Lean gilt das nach Protokoll nicht als geprüft. Ordner in `verallgemeinerung/`, wo nicht anders genannt.

- **Infektionsverläufe** (`infektionsverlauf`, `pr-046`), **Immunstufen** mit der genauen Grenze für eine Stadt (`immunstufen`, `pr-047`), **Sättigung** mit schwächeren Bedingungen (`saettigung`, `pr-052`).
- **Geschwindigkeit** des Einpendelns (`geschwindigkeit`, `pr-055`), **Impfung** (`impfung`, `pr-056`), **Todesfälle** durch die Krankheit (`todesfaelle`, `pr-057`), Hauptsatz unter schwächerer Bedingung (`hauptsatz`, `hauptsatz-handbeweis`, `pr-093-handbeweis`).
- **Neu in Runde 6, für Netze:**
  - Hauptsatz **ohne Ordnung der Sterberaten** (`ohne-ordnung`, `pr-102`): Für R0 ≤ 1 stirbt die Infektion immer aus, für R0 > 1 ist das Gleichgewicht immer stabil. Dass jeder Verlauf hineinläuft, ist nur unter einer Zusatzbedingung gezeigt.
  - **Frage von Tang, Teng und Jiang** (2015), bei gleichen Sterberaten bejaht (`allgemeines-f`, `pr-089`). **Todesfälle bei Ansteckung nach Anteil** (`todesfaelle-anteil`, `pr-090`), für eine Stadt sehr wahrscheinlich seit 2004 bekannt.
  - **Frage von Li u. a.** (2026, `gruppengroesse`, `pr-099`): ohne Todesfälle durch die Krankheit ja, mit ihnen im Allgemeinen nein. Exakte Gegenbeispiele, eines davon gegen Theorem 2 der Arbeit. Der Effekt dahinter ist im Grundsatz seit 1989 bekannt.
    Ausdrückliche Bedingungen an die Todesraten, bei Kontakten nur nach Gruppengröße (`gruppengroesse-todesraten`, `pr-108`): Bei gleichen Raten in allen Gruppen ist das Gleichgewicht bei jeder Todesrate eindeutig und stabil. Für jeden Verlauf ist die Schranke zu streng, um praktisch etwas zu sagen.
- Ansteckung schon im ersten Stadium (`erweiterung/SATZ.md`, Modell C, `pr-035`) und zwei Handbeweise der Vermutung (`pr-023`, `pr-024`).

## Offen

- **Vermutung 15** (arXiv 2109.05122, eine Stadt mit Impfung und zwei Stadien): **nicht entschieden**, kein Gegenbeispiel gefunden. Genest man aus dem ersten Stadium mindestens so schnell wie aus dem zweiten (κ ≥ γ), ist sie ganz behauptet, sonst zum Teil (`vermutung-15-passivitaet`, `pr-105`).
  Lebenslange Immunität ist nicht enthalten. Alle Teilsätze und der offene Rest: `vermutung-15-schwelle/STAND.md`.
- **Mathematik:** Impfung mit Latenzzeit, zwei Immunstufen mit Geburten, zwei Stadien mit κ > γ im Restfall (Netz). Hauptsatz ohne Ordnung der Sterberaten bei R0 > 1, alle Verläufe.
- **Neuheit ist für kein Ergebnis belegt** (`literatur/2026-12-22_kernergebnisse.md`). Der Hauptsatz ist für eine Stadt teilweise bekannt. Für Netze fanden wir nur Sätze unter Zusatzbedingungen.
  Im Volltext ungelesen und möglicherweise vorwegnehmend, zum Hauptsatz: Luo u. a. 2021 (wichtigste Lücke), Lahrouz u. a. 2012, Fan u. a. 2018, Muroya u. a. 2015, Yang u. a. 2017. Zu Vermutung 15: Essak und Boukanjime 2023. Zu Runde 6: Huang u. a. 1992, Hethcote und Thieme 1985, Thieme 1985 (`2026-12-22_gruppengroesse.md`, `2026-12-22_ohne-ordnung.md`).
  Teile sind bekannt, etwa die Funktion für die Immunen bei einer Population und Wellen durch viele Stufen.
- **Kein Mathematiker hat etwas davon gelesen.** Beweise, Prüfungen und Texte stammen von KI. Verfasser und Prüfer sind dasselbe Modell (Claude Opus 5.6) und können dieselben blinden Flecken haben.
- **Palomar:** Eingereicht ist nichts, das kann nur Justus. Die Fassung aus Pull Request 93 ist die Grundlage. Am 23.12. hat er entschieden, noch auf den Rest von Vermutung 15 zu warten und sie dann zu erweitern. Texte und Lean bestanden (`pr-036`, `pr-087`, `pr-093`), ein Red Team fand keinen Fehler in Sätzen und Beweisen (`palomar-red-team`).
  GPT 6.2 Sol las die acht Lean-Aussagen (`gegenlesen-gpt`) und den Handbeweis des Hauptsatzes (`gegenlesen-hauptsatz`), **nicht** die Lean-Beweise und nicht die übrigen Handbeweise. Lean lief dort nicht. Justus hat diesem Umfang für Abschnitt 8 des Protokolls zugestimmt.
