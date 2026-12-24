# Vermutung 15 für Städtenetze unter Bedingungen: der Beweis, wie er in Lean steht

Stand 23.12.2026, Claude Opus 5.6 (KI). Status der beiden Hauptsätze: **geprüft** nach Abschnitt 4 des Protokolls, am Stand `66c0c87` (`pruefungen/pr-160.md`, Zielaussage `pruefungen/pr-158.md`). Der Prüfer war eine andere Sitzung desselben KI-Modells. Kein Mathematiker hat den Beweis gelesen. Grundlage ist der Handbeweis `verallgemeinerung/impfung-netz-langsam/SATZ.md` (Pull Request 153, Stand `2d18d75`), hier **[S]**. Bezeichnungen von dort. Der Probelauf davor: `BERICHT.md`.

## 1. Was bewiesen ist

`networkTheorem` und `ratesTheorem` in `lean/SIRS/VaccinatedNetwork/Main.lean` beweisen die beiden Zielaussagen aus `Statement.lean`. Die Aussagen und Definitionen in `Statement.lean` sind seit dem Probelauf (Pull Request 158) unverändert, nur der Kopfkommentar ist ergänzt.

> Endlich viele Städte, alle Raten je Stadt verschieden, α, δ, γ + μ > 0, alle übrigen Raten ≥ 0, Netz unzerlegbar, R0 > 1. Dann gibt es ein Gleichgewicht mit Infizierten. Erfüllt jede Stadt dort (d) oder (e), dann ist es das einzige, es ist stabil, und jeder Verlauf läuft hinein, bei dem am Anfang noch jemand andere anstecken kann (`TwoStage.Params.infected`).
>
> `ratesTheorem`: Dasselbe, wenn jede Stadt (d) oder (e') erfüllt. Diese Bedingungen hängen nur von den Raten ab.

Außerdem (`HasSolutions`): Zu jedem erlaubten Start gibt es genau einen Verlauf, und er bleibt erlaubt.

**Beispiele, auf die der Satz in Lean angewandt ist:**

- `Examples.ringSlow_globallyStable`: Ring aus drei gleichen Städten mit langsamer Impfung und (d).
- `Examples.mixed_globallyStable`: zwei verschiedene Städte. Die eine erfüllt (e), aber weder (d) noch (e'). Die andere hat Geburten, schnelle Impfung und (d).

(e'') aus [S] ist ein Sonderfall von (e) (`condE_of_condE''`).

**Seitdem gibt es stärkere Sätze:** mit einfacheren Bedingungen `impfung-netz-einfach-lean/BEWEIS.md`, ganz ohne Bedingung an die Raten `impfung-netz-alle-raten-lean/BEWEIS.md`.

**Nicht enthalten:** R0 ≤ 1, die älteren Bedingungen aus `impfung-netz/SATZ.md`, die [S] ebenfalls zulässt, und geimpfte Neugeborene.

**Der Satz gilt nur unter Bedingungen.** Er enthält deshalb zwei ältere Lean-Sätze nicht als Spezialfall: `TwoStage.thresholdTheorem` (Netz ohne Impfung, κ ≤ γ, beliebig kurze Immunität) und `VaccinatedStages.conjecture15` (eine Stadt, alle Raten). `Examples.short_not_covered` ist eine Stadt ohne Impfung, die der ältere Satz abdeckt und dieser nicht. Darauf hat die Prüfung der Zielaussage hingewiesen (`pruefungen/pr-158.md`, Pull Request 159).

## 2. Wo der Beweis vom Handbeweis abweicht

| Stelle | Handbeweis [S] | Lean |
|---|---|---|
| Hilfsfunktion S(z) je Stadt | Steigung springt an zwei Stellen | stetig differenzierbar (Abschnitt 4) |
| z < z*, langsame Impfung (Lemma 4) | mehrere Unterfälle | kürzer: ein Produkt ist konkav in g₀, es reichen g₀ = 0 und g₀ = 1 |
| z < z*, schnelle Impfung (Lemma 3) | eigener Beweis | Sonderfall derselben Ungleichung (Abschnitt 5) |
| Schranke für x | x ≤ X, gilt nur im Grenzbereich des Verlaufs | x ≤ 2X − x*, gilt nach endlicher Zeit |
| Konvergenz (Abschnitt 9) | Grenzverläufe, V darf stellenweise konstant sein | V fällt überall streng, der vorhandene Konvergenzsatz genügt |
| Stabilität | Linearisierung, aus `impfung/SATZ.md`, Teil D | folgt aus V |
| Gleichgewicht | aus den Vorgängern übernommen | Rückführung auf das Modell mit einem Stadium ohne Impfung (Abschnitt 7) |

Unverändert übernommen sind Lemma 1 und 2, der Fall z > z* für langsame Impfung unter (e) (Abschnitt 8a) und der Infektionsteil über das Netz.

## 3. Der Aufbau

X_i ist der Anteil der Empfänglichen ohne Infektion, `*` das Gleichgewicht, 𝒢(r) = r − r* − r* ln(r/r*), M_i = a_i* + y_i*, z̃_i = (z_i + μ_i/δ_i)/M_i und κ, γ, ν **einschließlich** μ, wie in [S]. Die Funktion ist

```
V = Σ_i [ c_i (𝒢(x_i) + 𝒢(a_i)) + q_i/(α_i a_i*) · 𝒢(y_i) + c_i a_i* · mix_i(y_i/y_i*, a_i/a_i*) + c_i M_i · S_i(z̃_i) ]
```

- Die c_i > 0 gleichen die Matrix c_i x_i*(W^A_ij a_j* + W^I_ij y_j*) aus: Zeilensumme gleich Spaltensumme.
- q_i ≥ 0 ist der Anteil des zweiten Stadiums von Stadt i an ihrer Spaltensumme. Steckt dieses Stadium niemanden an, ist q_i = 0.
- mix(v, ε) = [ln((1 − θ)v + θε) − (1 − θ)ln v − θ ln ε]/(1 − θ), für θ = 1 ist es h(v/ε). Das ist r · L aus Lemma 1.

**Der Abstieg** (`Vdot_le`): Auf allen Zuständen mit x, a, y, z̃ > 0 ist

```
V' ≤ − Σ_i c_i J_i* · F_i ,      F = h(1/s) + (u/s)D − S'(z)z' + h(1 + θT) .
```

F_i hängt nur von Stadt i ab und ist (1) aus [S], Abschnitt 4. Alles Weitere über das Netz steckt in den Gewichten. Zu zeigen bleibt F > 0 außerhalb des Gleichgewichts, für jede Stadt einzeln.

## 4. Die Hilfsfunktion ohne Knicke

Einheiten: Γ = 1, a* + y* = 1. Q = z − z*, q = −Q/z* (also 1 − q = z/z*), b = 1 + n = δz*.

| Bereich | ν ≤ 1 | ν > 1 |
|---|---|---|
| Q > 0 | S' = ρ · min(Q, 1), ρ = δ²P/((1 + δ)R) | S' = ρ · min(Q, 1), ρ = δ²/(nR) |
| Q < 0, bq ≤ 1 | S' = −c₀ q/(1 − q) | S' = −q/(1 − q) |
| Q < 0, bq > 1 | S' = −c q/(1 − q), c = 1 − (1 − c₀)(1 − q)/(nq) | S' = −q/(1 − q) |

Hier ist c₀ = b/(ℓR). Für ν ≤ 1 gilt F > 0 unter (e) (`Units.Valid.loss_pos`), ganz ohne Schranke für x.

## 5. Schnelle Impfung, ν > 1, unter (d)

**z < z*.** Die Ungleichung aus `Deficit.lean` benutzt R nur über c₀ = b/(ℓR) und einige Vorzeichen. Setzt man dort b/ℓ statt R ein, wird c₀ = 1, und ihre Voraussetzungen sind für ν ≥ 1 erfüllt (`Fast.deficitData`).

**z > z*.** Sei p = min(Q, 1), t = 1/(nR), G = tδ²(1 + δ), Θ = θ · max(0, −T) ∈ [0, 1), σ = s/R. Es gelten t ≤ 1, P/R ≤ t(1 + δ), tn = 1/R und (tδ)² ≤ G. Wie in [S], (7), ist

```
F ≥ h(1/s) + (u/s)(nu − δQ) − tδ²p(ν − 1)ℓu + G pQ + Θ²/2 − tδ p Θ (1 − ℓu − Q) ,
```

streng, falls Θ > 0 ist.

- *s ≤ 1, w = 1 − s:* (u/s)(nu − δQ) ≥ δwp, und −(ν − 1)ℓu ≥ 0. Der Verlust ist höchstens tδpΘ + δwp, weil tℓΘ ≤ 1 ist. Und tδpΘ ≤ Θ²/2 + Gp²/2. Übrig bleibt Gp²/2 > 0.
- *s > 1:* Aus a + y > 0 folgt Q < 1, also p = Q. Die gemischten Glieder sind zusammen höchstens δ(1 + δσ)(u/s)Q. Zur Verfügung stehen (1/2 + ns)(u/s)² + GQ²/2, das reicht für

  ```
  (1 + δσ)² ≤ (1 + 2ns) · t(1 + δ) = t(1 + δ) + 2σ(1 + δ) .
  ```

  **Hier geht die Schranke für x ein.** Aus 1 < s ≤ 2R − 1 folgt 1/R < σ ≤ 2 − 1/R, also |σ − 1| ≤ P/R und (σ − 1)² ≤ P/R ≤ t(1 + δ). Mit δ ≤ 1 ist (1 + δσ)² ≤ 1 + 2δσ + σ² = (σ − 1)² + 2σ + 2δσ, und das ist höchstens die rechte Seite.
  Der Verlust tδQΘ ist durch Θ²/2 + GQ²/2 gedeckt. Der Rest ist positiv: Für Θ > 0 ist die Abschätzung oben streng, für Θ = 0 bleibt GQ²/2.

s ≤ 2R − 1 heißt x ≤ 2X − x*.

## 6. Kein Verlauf gerät an den Rand

1. **Sofort nach dem Start ist alles positiv** (`domain_of_infected`). Startet ein Verlauf mit Infizierten, dann sind für t > 0 in jeder Stadt x, a, y > 0 und z + μ/δ > 0. Grund: Ein Anteil, der zur Zeit t > 0 null ist, hat dort Ableitung null, und die Gleichungen reichen das über das unzerlegbare Netz weiter, bis nirgends mehr jemand infiziert wäre. z selbst kann bei Geburten null sein, darum rechnet V mit z + μ/δ.
2. **x fällt unter jede Schranke über X** (`eventually_x_lt`, `x_lt_of_lt`), denn x' ≤ (δ + ν)(X − x). Wegen x* < X ist irgendwann in allen Städten x < 2X − x*, und so bleibt es.
3. **Die Mengen V ≤ C halten Abstand vom Rand** (`exists_compact_sublevel`). Jeder Summand von V ist ≥ 0. 𝒢(x) und 𝒢(a) halten x und a von 0 fern (Gewicht c_i > 0), S hält z̃ fern. y hängt nicht an seinem eigenen Gewicht, das null sein kann, sondern an mix: Bleibt ε zwischen zwei positiven Zahlen, dann geht mix(v, ε) → ∞ für v → 0 (`mix_lower`).

## 7. Das Gleichgewicht

Im Gleichgewicht ist y_i = (α_i/γ_i) a_i und x_i = X_i − T_i a_i mit T_i = [δ_i(1 + α_i/γ_i) + r_i]/(δ_i + ν_i) > X_i. Also ist a das Gleichgewicht des vorhandenen Modells mit einem Stadium ohne Impfung, Infektionsraten X_i(W^A_ij + W^I_ij α_j/γ_j), Genesung r_i und passendem Immunverlust. Beide Modelle haben dasselbe R0. Existenz bei R0 > 1 kommt damit aus dem vorhandenen Satz (`exists_isEndemic`).

## 8. Schluss

- **Konvergenz** (`globallyStable`): Ab einer Zeit T liegt der Verlauf in {x, a, y, z̃ > 0, x ≤ 2X − x*}. Dort ist V stetig, hat sein strenges Minimum bei e, fällt außerhalb von e streng, und V ≤ C ist kompakt. `tendsto_of_strictLyapunov` gibt die Konvergenz.
- **Stabilität:** {x, a, y, z̃ > 0, x < 2X − x*} ist eine offene Umgebung von e, und wer dort startet, bleibt dort. V fällt also von Anfang an (`stable_of_antitone`).
- **Eindeutigkeit:** Ein zweites Gleichgewicht wäre ein konstanter Verlauf, der gegen e läuft.
- **(d) oder (e) je Stadt:** Für ν + μ ≤ Γ folgt (e) aus (d). Für ν + μ > Γ ist nur (d) möglich, dann gilt Abschnitt 5 (`Valid.hasStore`).

## 9. Dateien in `lean/SIRS/VaccinatedNetwork/`

Aus dem Probelauf, unverändert: `Statement`, `Storage`, `Deficit`, `City`, `Conditions`, `Example`. Neu, ohne `Mixed.lean` zusammen 1.956 Zeilen (geschätzt waren 1.300 bis 2.000):

| Datei | Inhalt | Zeilen |
|---|---|---|
| `Fast.lean` | Abschnitt 5 | 431 |
| `Dynamics.lean` | Existenz der Lösungen, Abschnitt 6, Punkt 1 und 2 | 252 |
| `Equilibrium.lean` | Abschnitt 7 | 193 |
| `Mix.lean` | die Funktion mix | 128 |
| `LyapunovV.lean` | V und der Abstieg, Abschnitt 3 | 446 |
| `Main.lean` | Abschnitt 6, Punkt 3, Abschnitt 8, Endsätze | 506 |
| `Mixed.lean` | (e''), zweites Beispiel, Grenze des Satzes. Aus der Prüfung (159) übernommen | 192 |

## 10. Geprüft und nicht geprüft

- `lake build SIRS` läuft durch. Quelltextprüfung bestanden. `AxiomAudit.lean` über alle Module von `SIRS`: nur propext, Classical.choice, Quot.sound. `leanchecker` nimmt alle dreizehn Dateien dieses Ordners an. Kein `sorry`.
- Ob die Zielaussage dem Handbeweis entspricht, prüft Lean nicht. Eine andere Sitzung hat sie am Stand `226adb1` verglichen (`pruefungen/pr-158.md`) und am Stand `66c0c87` den Beweis und diesen Text geprüft: bestanden, nur kleine Textbefunde (`pruefungen/pr-160.md`). Beide GitHub-Prüfungen sind an diesem Stand grün.
- **`Mixed.lean` ist nicht unabhängig gelesen.** Die Datei stammt bis auf Namen, Kommentare und den Schlusssatz vom Prüfer selbst. Lean nimmt sie an. Die beiden Hauptsätze benutzen sie nicht.
- Neuheit: hier nicht untersucht, siehe `literatur/2026-12-23_vermutung-15-netz-langsame-impfung.md`.
