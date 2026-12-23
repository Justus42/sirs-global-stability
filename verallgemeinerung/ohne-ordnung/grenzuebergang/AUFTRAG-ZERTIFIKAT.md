# Auftrag für eine zweite Sitzung: das Zertifikat im Grenzmodell

23.12.2026, Claude Opus 5.6.

**Ziel.** Ein Satz in Lean, ohne `sorry` und ohne `native_decide`, nur mit den Axiomen `propext`, `Classical.choice`, `Quot.sound`:

```lean
theorem exists_certificate : Nonempty (Certificate (Fin 200) prev)
```

`Certificate` und `prev` stehen in `lean/SIRS/Unordered/Counterexample/Certificate.lean`. **Diese Datei ist die Schnittstelle.** Ihre Felder sind die Bedingungen (Z1) bis (Z6) aus `BEWEIS.md`, zum Teil mit anderen Schranken: In Lean ist die Welle schärfer verlangt (10⁻¹³ statt 10⁻¹²), die Ableitung lockerer (10⁻⁵ statt 10⁻⁶), weil sie die teure Rechnung ist. Maßgeblich ist Lean.
Der zweite Auftrag braucht vom übrigen Beweis nur `Limit.lean` und `Certificate.lean`. Er berührt weder das echte Modell noch die schnellen Größen.

**Grenzen.** Eigener Zweig und eigener Pull Request. Neue Dateien nur unter `lean/SIRS/Unordered/Counterexample/CertificateData/`, Erzeuger und Protokolle unter `verallgemeinerung/ohne-ordnung/zertifikat/`. Eine Schranke in `Certificate.lean` ist im Weg: nicht ändern, sondern melden, ich rechne nach, ob sie nachgeben kann.

## Koordinaten

Spalten und Zeilen von `V`, `A` gehören zu `Fin 200 ⊕ Fin 200`: `inl j` ist log ζ_j, `inr j` ist **20·log P_j** (nicht log P_j). `(R ξ) i = ξ (prev i)`. Zeitvariable s ∈ [0,1], die Dauer τ steckt als Faktor in den Gleichungen.

## Werte (Gleitkomma, `limit_values.py`)

| Feld | verlangt | gefunden |
|---|---|---|
| `τ_near` | 10⁻⁴ | 4,68·10⁻⁵ |
| `range` für ζ, P | [0,08; 1,55], [0,92; 1,08] | [0,0817; 1,5072], [0,9515; 1,0653] |
| `speed` | 1,5 | 1,4282 |
| `rate` | 1,6 | 1,5365 |
| `V_le` | 2,6 | 2,4977 |
| `A_le` | 3600 | 2749,2 |
| `A_inv` | 0,2 | 0,013 (A auf 4 Stellen nach dem Komma gerundet) |
| `not_const` | Faktor 1,01 | Spannweite von log ζ ist 2,9 |

**Startpunkt:** `wave_start.npy` (log ζ, log P), mit Newton auf mehr Stellen gebracht. **ℓ:** Einheitsvektor an `inl 199`, dem Paar mit der größten Geschwindigkeit am Anfang. Startpunkt und ℓ nicht wechseln, ohne `V_le` und `A_le` neu zu rechnen.

## Vorschlag für die Daten

- **Welle.** [0,1] in gleiche Stücke teilen, auf jedem Stück z_j und q_j als Polynome mit rationalen Koeffizienten (Taylor, Nenner eine Zweierpotenz). Anfangswert eines Stücks ist genau der Endwert des vorigen, dann ist die Kurve stetig. 400 kleine Polynome je Stück, das ist billig, also ruhig 60 Bit und mehr.
- **Fehler der Welle.** Mit den Nennern z_j und q₋z₋ durchmultiplizieren. Dann ist die Bedingung eine Polynomungleichung, und die Summe der Beträge der Koeffizienten genügt als Schranke.
- **Ableitung.** In Pull Request 139 lief eine Fassung mit vier Teilschritten, jeder mit eigener Ableitung U_k ab der Einheitsmatrix, höchstens rund 40 Einträge je Spalte. Dann ist V(s) = U_k(s)·V(t_k) auf Stück k. Das ist stetig, und der Fehler von V ist höchstens der Fehler von U_k mal 2,6. V(1) ist ein Produkt aus vier schwach besetzten Matrizen, das man mit einer gerundeten Matrix D vergleicht.
- **Matrix.** 1 − A·M = (1 − A·D) + A·(D − M). Der erste Teil ist die Rechnung aus Pull Request 139 (8 s), für den zweiten genügt ‖D − M‖ ≤ 10⁻⁵, denn 3600·10⁻⁵ = 0,036. Ein bis zwei Stellen Reserve sind da.

**Vorarbeiten in Pull Request 139**, Ordner `verallgemeinerung/ohne-ordnung/lean-abschaetzung/`: `gen_matrix.py`, `gen_variation.py`, `taylor.py`, `MatrixSound.lean` (Richtigkeit der Matrixprüfung, bewiesen). Dort sind die Koordinaten anders skaliert (Gewicht 0,05 statt Faktor 20), das ist beim Übernehmen umzurechnen.

## Reihenfolge

1. Welle: Daten, Prüfung im Kern, Satz „die Prüfung bedeutet die Ungleichung für alle s“. Klein, zeigt den Weg für Polynome.
2. Dasselbe für die Ableitung. Das ist das unsicherste Stück: Verlangt sind Schranken je Zeile, bisher geprüft war je Spalte und je Koeffizient.
3. Matrix. 4. Zusammensetzen.

**Vorsicht:** Eine erzeugte Datei sollte im Bau unter etwa 3 GB und einer Minute bleiben, sonst auf mehrere Dateien verteilen. Lange Zahlen je Spalte einzeln ablegen, eine einzige sehr lange Zahl liest Lean quadratisch langsam.
