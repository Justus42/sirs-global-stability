# Prüfung: Netzsatz mit lebenslanger Immunität (δ = 0), in Lean

24.12.2026, Prüfer: Claude Opus 5.6 (KI), eigene Sitzung, am Beweis nicht beteiligt.
**Geprüfter Stand:** `1a5b7630cce1e814b42b16a865a120a71626ca15`, Kopf von Pull Request 165, ein Commit auf `5ff6f8e`. Eigene Programme: `code/netzsatz-lebenslang-lean/`.

## 1. Urteil

| Gegenstand | Urteil |
|---|---|
| **`lifelongThresholdTheorem`** (κ ≤ γ oder δ + ν ≤ γ oder δ = 0 je Stadt) | **bestanden**, Lean sagt dasselbe wie der Klartext |
| **`coveredLifelongTheorem`, `lifelongUnconditionalTheorem`** | **bestanden** |
| **Ältere, schon geprüfte Sätze nach dem Umbau** | **bedeuten genau dasselbe wie vorher**, in Lean nachgewiesen (Abschnitt 3) |
| Kontrollen aus `check.sh` | **laufen durch**, alle Negativkontrollen werden abgelehnt |
| Beispiel `ringLifelong` | echt, von den älteren Sätzen nicht abgedeckt |
| `impfung-netz-lebenslang-lean/BEWEIS.md` | **bestanden**, keine falsche Aussage gefunden |

**Ganzer Kopf von Pull Request 165: aus Sicht der Prüfung frei.** Bis `8406a56` gilt `pr-165.md` (Pull Request 167), bis `5ff6f8e` gilt `netzsatz-einfach-lean.md`, der Rest steht hier.

**Vor dem Mergen nachsehen:** Punkt 1 aus Abschnitt 4 des Protokolls. Beim Schreiben lief auf GitHub für diesen Commit noch „Build“, „Build, axiom audit, controls“ stand aus. „Geprüft“ gilt erst, wenn beide grün sind.

> Endlich viele Städte, alle Raten je Stadt verschieden, α > 0, γ + μ > 0, δ + μ > 0, übrige Raten ≥ 0, Netz unzerlegbar, Neugeborene nicht geimpft. In jeder Stadt gelte κ ≤ γ oder δ + ν ≤ γ oder δ = 0.
> Bei R0 ≤ 1 läuft jeder Verlauf in den Zustand ohne Infektion, und dieser ist stabil. Bei R0 > 1 ist er nicht stabil. Dann gibt es genau ein Gleichgewicht mit Infizierten, es ist stabil, und jeder Verlauf läuft hinein, bei dem am Anfang noch jemand andere anstecken kann.

**Was das nicht heißt:** Eine Stadt ohne Geburten und ohne Immunitätsverlust (δ = μ = 0) ist ausgeschlossen. Über κ > γ mit kurzer Immunität sagt der Satz nichts. Neuheit habe ich nicht untersucht. Prüfer und Verfasser sind dasselbe Modell, kein Mathematiker hat das gelesen.

## 2. Befunde, nach Schwere

**Schwer: keine. Mittel: keine.**

### Klein

1. **`lean/README.md`** nennt `unconditionalTheorem` („without any further condition“), aber nicht `lifelongUnconditionalTheorem`. So liest es sich, als gälte die Aussage für alle Raten nur bei δ > 0.
2. **Drei Befunde aus `netzsatz-einfach-lean.md` stehen noch:** „enthält also `networkTheorem`“ ist etwas zu stark (Befund 1), Γ ist nicht erklärt (Befund 3), die Verweise auf `pr-165.md`, `pr-166.md` und `impfung-netz-alle-raten/` gehen erst nach dem Mergen von 167, 169 und 166 (Befund 4). Befund 2 ist im Klartext behoben, soweit er δ = 0 betraf. Der Kopf von `CoveredStatement.lean` verweist nicht auf den neuen Satz, und dass für eine einzelne Stadt nichts offen ist, fehlt weiter.

### Hinweise, keine Fehler

- `ringLifelong` braucht den dritten Fall nicht: Die Stadt mit δ = 0 erfüllt auch δ + ν ≤ γ (`ringLifelong_second`). Neu gegenüber den alten Sätzen ist dort nur, dass δ = 0 erlaubt ist. Der Klartext sagt das in Abschnitt 1 selbst. Ein Beispiel, das wirklich nur den dritten Fall erfüllt, habe ich ergänzt (Abschnitt 4).
- `Basic` verlangt δ + μ > 0 in **jeder** Stadt. Das steht so auch im Klartext.

## 3. Bedeuten die älteren Aussagen dasselbe wie vorher?

**Ja.** Drei voneinander unabhängige Nachweise:

1. **`Params.Valid` ist gleich geblieben.** Ich habe die alte Definition aus `5ff6f8e` wörtlich in mein Programm kopiert und in Lean bewiesen: alt und neu sind dieselbe Eigenschaft (`oldValid_iff`, `oldValid_eq`). Die zwei neuen Forderungen δ ≥ 0 und δ + μ > 0 folgen aus δ > 0 und μ ≥ 0. Außerdem gilt `Valid` ⇔ `Basic` und δ > 0 (`basic_iff`).
2. **Vergleich aller Definitionen und Sätze des Projekts** in beiden übersetzten Ständen (`Dump.lean.txt`, Vergleich über Prüfsummen des Lean-Ausdrucks):

| Von 2.820 Einträgen in `5ff6f8e` | Anzahl |
|---|---|
| unverändert | 2.726 |
| geändert | 39 |
| unter altem Namen verschwunden | 55 |

   - Unter den **Definitionen** hat sich nur `Params.Valid` (mit den vier automatisch erzeugten Teilen) und `Params.domain` geändert.
   - `Params.domain` ist ein Hilfsgebiet im Beweis und kommt in keiner Zielaussage vor. Statt z + μ/δ > 0 steht dort δz + μ > 0, für δ > 0 gleichwertig (`domain_iff`).
   - Alle Zielaussagen (`NetworkTheorem`, `RatesTheorem`, `UnconditionalTheorem`, `ThresholdTheorem`, `CoveredTheorem`, `CoveredThresholdTheorem`, `SimpleThresholdTheorem`), das Modell, R0, `IsEndemic`, `GloballyStable` und die Bedingungen (d), (e), (e'), `CondA` sind **unverändert**, und ihre Beweise haben noch denselben Typ.
   - Die übrigen geänderten Einträge sind Hilfssätze, die jetzt nur `Basic` verlangen, manche dazu δ > 0 für die eine Stadt. Von den 55 verschwundenen gibt es jeden unter `Params.Basic.…` wieder.
   - Außerhalb von `VaccinatedNetwork/` hat sich nichts geändert.
3. **Kontrollen unberührt:** `scripts/`, `controls/`, `Challenge`, `Solution`, die Paketdateien und `.github/` sind gegenüber `5ff6f8e` unverändert.

## 4. Sagt Lean, was der Klartext sagt?

| Begriff | Befund |
|---|---|
| Voraussetzungen | nur `Params.Basic` und die Bedingung je Stadt. Nichts versteckt, alles steht im Klartext |
| dritter Fall | nötig nur bei κ > γ **und** ν > γ, wie im Klartext gesagt |
| `CondA` bei δ = 0 | gilt für κ > γ von selbst (`condA_of_zero`), nachgerechnet: links steht 0 |
| „Aussterben“, „läuft hinein“, „stabil“ | dieselbe Definition `ThresholdLaw` wie in den älteren Sätzen |
| „enthalten die drei älteren Sätze“ | in Lean nachgewiesen, nur aus den Aussagen: `simple_of_lifelong`, `covered_of_lifelong`, `unconditional_of_lifelong` |

**Eigene Fassung** (`Probe2.lean.txt`): das Modell als vier einzelne Gleichungen, δ ≥ 0 und δ + μ > 0, ohne die Begriffe des Projekts. Aus `LifelongThresholdTheorem` folgen in Lean Existenz der Verläufe (`runs_exist`), Aussterben und Konvergenz (`plain`) und Stabilität (`plain_stable`) in einzelnen Zahlen je Stadt.

**Eigenes Beispiel für den dritten Fall** (`life`): eine Stadt mit δ = 0, κ = 2, γ = 1, ν = 3, α = μ = 1. Sie erfüllt nur „δ = 0“ (`life_only_third`). R0 > 1 gilt genau für Ansteckungsrate über 16 (`life_R0`), beide Seiten der Schwelle kommen also vor. Bei 100 gibt es ein stabiles Gleichgewicht mit Infizierten (`life_stable`).

**`ringLifelong`:** `Basic`, R0 > 1 und die Bedingung sind einzeln bewiesen, ebenso dass `Valid` nicht gilt. Die Angaben „lebenslang, ein Jahr, zehn Tage“ stimmen mit den Raten überein.

## 5. Bau, Axiome, Kontrollen

Eigene Bauergebnisse vorher gelöscht, nur Mathlib aus dem offiziellen Zwischenspeicher:

| Schritt | Ergebnis |
|---|---|
| `check.sh build` | alles gebaut, kein Fehler. Dieselben 18 Warnungen wie in `5ff6f8e`: `sorry` in den Aufgabenblättern `Challenge…` und den Negativkontrollen (dort gewollt) und ein Hinweis zu einem großen Exponenten |
| Axiome der drei neuen und der sieben älteren Sätze | nur `propext`, `Classical.choice`, `Quot.sound` |
| `check.sh verify` | `ALL CHECKS PASSED`: Quelltextprüfung, Axiome aller Module, Kernprüfung (231 Module), alle Negativkontrollen abgelehnt |
| Kopfzeile `module` | in allen 256 `.lean`-Dateien des Repos |

Abweichungen vom normalen Ablauf wie beim ersten Bericht: Kernprüfung mit drei Modulen gleichzeitig, und `check.sh compare` lief hier **nicht** (es betrifft nur die Palomar-Einträge, deren Dateien unverändert sind, und läuft auf GitHub mit).

## 6. Beweis gegen Klartext

`PermanentCert.lean`, `PermanentMain.lean`, `exists_barrier_zero` und die Änderungen an `CoveredMain.lean`, `LateCert.lean`, `Main.lean`, `Clock.lean`, `Dynamics.lean` und `Extinction.lean` habe ich gelesen. Dass der Beweis stimmt, entscheidet Lean. Der Klartext beschreibt, was dort steht. Von Hand nachgerechnet:

- **Abschnitt 3 (R0 ≤ 1):** (D + a)' = −A(D + a) + (A − r)a, dann A − r < Ap mit p = A/(A + r), und D < −ca aus p + 2c < 1 und a ≤ 1.
- **Abschnitt 4 (R0 > 1):** (u + b)' = −(mu + rb). Die Schranke r·((u + b)²)' ≤ (m + r)²u² − r²b² stimmt, die Differenz ist ((m + r)u + rb)² + 2rmu² ≥ 0.
- **Abschnitt 2 (schon bekannt):** Im Original nachgelesen (arXiv 2202.02993v2, Abschnitt 5.1, Theorem 14): lebenslange Immunität, R0 > 1, α und beide Genesungsraten in allen Gruppen gleich, μ und ν je Gruppe verschieden. Der Klartext gibt das richtig wieder.

**Numerik, nur ein Hinweis:** 6.000 zufällige Netze mit 1 bis 4 Städten, in jedem mindestens eine Stadt mit δ = 0, 2.435 davon mit einer Stadt, die nur den dritten Fall erfüllt. Kein Gleichgewicht war lokal instabil. 600 Verläufe bei R0 > 1 liefen ins Gleichgewicht, 600 bei R0 = 0,8 in den Zustand ohne Infektion. Bei einem brach das Rechenverfahren in einem tiefen Wellental ab, mit logarithmischen Größen neu gerechnet passt auch er. Eine Positivkontrolle gab es nicht.
