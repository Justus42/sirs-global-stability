# Prüfbericht: Gegenbeispiel mit Todesfällen (Lean-Aussage und Handbeweis)

24.12.2026, Claude Opus 5.6 (KI), eigene Sitzung, an Aussage und Beweis nicht beteiligt.
Geprüft: Zweig `claude/project-thread-iie2zi`, Commit `205cd4e`.
- `lean/SIRS/FatalNetwork/Counterexample/Statement.lean`, SHA-256 `143264e6f576199ae286e64387057e8627aeac6135671b28d12b1a9f1b2bea5d`
- `verallgemeinerung/todesfaelle-gegenbeispiel-lean/BEWEIS.md`, SHA-256 `935ecc4f66cd96e7b78e0ab165fef123f000fbc8acaaed116b651a50802c0f9c`

## Ergebnis

**Die Lean-Aussage sagt, was der Klartext sagt. Im Handbeweis habe ich keine Lücke gefunden.** Drei Textstellen sind zu berichtigen (unten), keine betrifft die Definition oder ein Ergebnis.
Der Satz selbst ist damit nicht in Lean bewiesen. Er bleibt „behauptet“, bis der Lean-Beweis steht.

## Teil 1: Lean-Aussage

| Klartext | Lean | Urteil |
|---|---|---|
| Lösung für alle Zeiten | `Solves`: Ableitung gleich Feld für jedes t ≥ 0, bei 0 einseitig | stimmt |
| zulässig, infiziert | `u 0 ∈ admissible`, `u 0 ∈ infected`. Dass sie zulässig bleibt, folgt aus `UnconditionalTheorem` | stimmt |
| läuft nicht ins Gleichgewicht | `∀ e, ¬ Tendsto u atTop (𝓝 e)`, also gegen gar keinen Zustand, auch keinen unzulässigen. Stärker als der Klartext | stimmt |
| R0 > 1 | `1 < P.R0`, dieselbe Definition wie in `FatalTheorem`. x₀ und die Matrix mit beiden Stadien nachgerechnet | stimmt |
| zulässige Raten, unzerlegbar | `P.Valid`. Mathlib `IsIrreducible`: Einträge ≥ 0, von jeder Stadt zu jeder ein Weg | stimmt |
| Impfung nach der Geburt, Immune sterben zusätzlich | je Stadt δ, ν, dZ alle positiv oder alle null | stimmt, siehe Befund 4 |

**Leer oder zu leicht?** Nein. n = 0 scheidet wegen `infected` aus. Alle Geburtenraten sind positiv, deshalb bleibt jede Lösung beschränkt, und keine Größe bleibt nur deshalb stehen oder schwanken, weil ihre Abgangsrate null ist.
Würden a und y in allen Städten konvergieren, so auch der Ansteckungsdruck, und dann x und z (lineares System, Spaltensummen −(μ + Druck) und −(μ + dZ), also abklingend). Eine Lösung wie in der Aussage hat also Infiziertenzahlen, die nicht konvergieren. (Von Hand, nicht in Lean.)

**Enger als der Klartext?** Die Zusätze (p = 0, dA = dY = 0, κ = γ > 0, WA = WI) machen die Existenzaussage nur stärker.

**Widerspruch?** Nein. `UnconditionalTheorem` behauptet für R0 > 1 genau ein Gleichgewicht mit Infektion, aber keine Konvergenz dorthin. `FatalTheorem` ist nicht anwendbar: Städte der ersten Art verletzen (A), (B) und (C).

**Gegenprobe in Lean** (`code/StatementCheck.lean`, übersetzt, nur die drei üblichen Axiome). Aus der Aussage und den bewiesenen Sätzen folgt: Es gibt eine Stadt der ersten Art. Jede Stadt mit δ > 0 verletzt (A), (B), (C), jede mit δ = 0 erfüllt alle drei. Die Lösung bleibt zulässig und verfehlt sowohl das Gleichgewicht mit Infektion als auch den Zustand ohne Infektion. `FatalTheorem` ohne seine Bedingung an die Städte ist widerlegt.

## Teil 2: Handbeweis

Jeden Schritt nachgeleitet, dazu `code/check.py`, geschrieben ohne die Programme des Verfassers. Es rechnet nur mit Brüchen, zwei Läufe, alles bestanden.

- **Netz (1):** Alle 1600 Gleichungen gehen im Gleichgewicht bei K = 10³² exakt auf, alle Werte positiv. R0² = 2,85·10²⁹ exakt über 1.
- **Ein Stadium genügt:** Stimmt. κ = γ und W^A = W^I machen b = a + y zu einem geschlossenen System. (2.1) bis (2.5), (5.1), (5.2) wurden aus dem vollen Feld mit beiden Stadien und beliebiger Aufteilung a : y abgeleitet, exakt bei n = 200, K = 10³².
- **Lemma 1 bis 3:** Alle Ungleichungen aus den Bereichen neu hergeleitet, alle gelten. Dazu Angriff mit dem echten Feld an den Rändern (je Lauf 1.500 Punkte für Lemma 1, 2.000 Paare für Lemma 2): immer nach innen.
- **Fehler gegenüber dem Grenzmodell:** (5.3), (5.4) stimmen. In 7 braucht a₀ = 1,3·10⁷·20D/K, dass τ nahe 1 ist (nicht nur ≤ 1,1). Das ist in Ω erfüllt.
- **Zertifikat:** Die Angaben in 6 stimmen mit der Struktur `Certificate` überein, m, c, Drehrichtung und Grenzmodell ebenso (`code/CertificateCheck.lean`). Die 10⁻¹³ für das Schließen der Welle folgen aus den Schranken 5·10⁻¹⁵ und 4·10⁻¹⁵ dort. Lemma 4 ist `linearise` mit denselben Vorfaktoren. `exists_certificate`, hier neu gebaut, hängt nur an den drei üblichen Axiomen.
- **Schritt 1 und 2, Abbildung:** Φ(Ω) ⊂ Ω mit höchstens 4,4·10⁻⁸ < 5·10⁻⁸, Verkleinerung höchstens 0,7184. Beides nachgerechnet.
- **Schluss (8):** Stimmt, auch ohne Aussage über a, y einzeln und z in C.
- **Gleitkomma, kein Beweis** (`code/sim.py`, volles Modell mit beiden Stadien, eigene Gleichungen): Unterschied zur Drehung 20,4/K bei K = 10³ und 20,6/K bei 3·10³, ohne Drehung 1,2. Passt zu den 21/K des Verfassers.

**Kontrollen:** falsche Impfrate, fehlendes Glied G₋q, Schranke 20 statt 2000 für δY und 1500 statt 2500 für δG fallen alle auf. Ein erster Kontrollversuch mit 200 statt 2000 für δY schlug nicht an. Die 2000 ist also großzügig gewählt, das schadet nicht.

## Befunde

1. **`Statement.lean`, Kopfkommentar:** „it fails if the susceptible are vaccinated and the immune die from the additional causes“ ist falsch, wie es dasteht. Bei lebenslanger Immunität gilt (C) und damit `FatalTheorem`. Es muss „can fail“ heißen und die nachlassende Immunität nennen.
2. **`BEWEIS.md`, Abschnitt 4, δG:** „0,9·140 > 125 + 1“ stimmt nicht, beide Seiten sind 126. Mit den Werten in der Klammer (294 und 12) gilt der Schritt mit großem Abstand. `constants.py` prüft diese Zeile nicht.
3. **`BEWEIS.md`, Abschnitt 1:** `identities.py` prüft vom Gleichgewicht nur x, b, z in M und a + y = b, und V˙ = K(Pv − V) ist dort eingesetzt statt abgeleitet. Der Text klingt nach mehr. Inhaltlich stimmt alles.
4. **Hinweis:** Dass eine Stadt der ersten Art vorkommt, steht nicht in der Aussage, es folgt erst aus `FatalTheorem`.
5. **Hinweis:** Städte der zweiten Art erfüllen auch (B), nicht nur (A) und (C).

## Nicht geprüft

Neuheit. Ob der Beweis sich in Lean wirklich so umsetzen lässt. Die Quellen [L] und [Z] nur so weit, wie der Text sich auf sie beruft.

## Nachlese: Commit `4d58c50` (Pull Request 232)

- `Statement.lean`, SHA-256 `af03bd301cf15c5b6465a5421fd4d0b7c56b97ede95ae157ac2f13f64afb9b53`
- `BEWEIS.md`, SHA-256 `037bc26dbe281bd6f199e19562f07b52a2b0cf0665cb6b2aa6374dba63599f09`

**In Ordnung.** Gelesen ist der ganze Unterschied zu `205cd4e` in Aussage, Handbeweis, Programmen und `lean/README.md`.
- Die Definition `CounterexampleStatement` ist Zeichen für Zeichen unverändert, geändert sind nur Kommentare.
- Alle fünf Befunde sind erledigt. Die neue Zeile zu δG stimmt: 0,9·294 − 12 = 252,6 ≥ 252.
- `constants.py` und `identities.py` neu gelaufen, Ausgaben gleich den abgelegten.

**Der neue Lean-Beweis** (`counterexample` in `Final.lean`): hier im Container gebaut, ohne `sorry` und ohne `native_decide`. `#print axioms` zeigt für `counterexample` und `not_thresholdLaw` nur `propext`, `Classical.choice`, `Quot.sound` (`code/FinalCheck.lean`). Der bewiesene Satz ist genau die hier geprüfte Aussage.
Die Raten von `net` in `Network.lean` stimmen mit Abschnitt 1 von `BEWEIS.md` überein. Die Beweise in den zehn neuen Dateien habe ich nicht gelesen. Von Abschnitt 4 des Protokolls fehlt noch Punkt 1: Der Lauf auf GitHub für `4d58c50` war beim Schreiben nicht fertig.

Der erste Absatz unter „Ergebnis“ (nicht in Lean bewiesen) galt für `205cd4e`.
