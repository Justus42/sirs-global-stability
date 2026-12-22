# Prüfung: Handbeweis des gemeinsamen Hauptsatzes

Geprüft: `verallgemeinerung/hauptsatz/SATZ.md` auf dem Zweig `claude/project-thread-abq0ar`, Commit `abf0438239abab19f6a555793dfcb7e328378d5c`. Einen Pull Request dazu gab es noch nicht.
Datum: 22.12.2026. Prüfer: Claude Opus 5.6, frische Sitzung, am Beweis nicht beteiligt.
Gelesen: `CLAUDE.md`, Abschnitt 4 des Protokolls, `SATZ.md` und `check_v.py` mit Ausgaben. Für die Sonderfälle: `lean/SIRS/Model.lean`, `lean/SIRS/Demography/Statement.lean` und die Aussagen in den Pull Requests 52 (`a6a38b6`), 56 (`9e5a790`), 57 (`bfeaa76`).
Als Vorlage für die Form: `pruefungen/pr-046.md`. Nicht gelesen: `STATUS.md`, `LOG.md`, andere Threads, der Lean-Code zum Hauptsatz.

## Urteil

**Der Satz und sein Beweis: bestanden.** Kein Fehler, kein Gegenbeispiel. Jeder Schritt trägt, die Lean-Arbeit kann darauf aufbauen. Der Status bleibt **behauptet**, bis der Lean-Beweis geprüft ist.
**Der Text dazu sagt an zwei Stellen etwas mehr, als der Satz hergibt** (Befund 1 und 2). Beides berührt den Beweis nicht. An vier weiteren Stellen ist der Beweis richtig, aber knapp.

| Aussage | Urteil |
|---|---|
| Abschnitt 2: Modell, Voraussetzungen, x0, z0, R0, Lipschitz-Aussage über g | bestanden |
| Abschnitt 3, Schritt 1: Netz, E ≥ 0 je Stadt genügt | bestanden |
| Schritt 2: Formel (1), Grundrechnung (2) | bestanden, auch symbolisch |
| Fall I (ν ≥ γ) mit 1 − s − ℓ > 0 und A ≥ s + ℓ | bestanden |
| Fall IIa mit ρ > 0, ℓ < 1, A ≥ ℓ und C ≥ 0 | bestanden, zwei Begründungen fehlen (Befund 4) |
| Fall IIb, Fall IIc, geschlossene Städte | bestanden, eine Stelle knapp (Befund 5) |
| Schritt 3: aus 2. folgt (K) | bestanden |
| Schritt 4: Konvergenz, Stabilität, Eindeutigkeit | bestanden |
| Schritt 5: Existenz | bestanden |
| Abschnitt 4: R0 ≤ 1 | bestanden, die Einzelheiten zum Maximum fehlen (Befund 6) |
| „Schwächste Bedingung“ (K) genügt bei R0 > 1. Für ν = 0 ist (K) gleich (A) aus Pull Request 57 | bestanden |
| Abschnitt 5: ohne (K) stabil gegen kleine Störungen | bestanden |
| Ohne (K) eindeutig | richtig, aber im Text **nicht bewiesen** (Befund 3) |
| Sonderfälle Gatti und Como, Geburten, Todesfälle | bestanden |
| Sonderfall Sättigung (Pull Request 52) | **Lücke** (Befund 1) |
| Sonderfall Impfung (Pull Request 56) | bestanden bis auf den Rand γ = 0 (Befund 2) |
| Abschnitt 6: Zahlen | bestanden, Läufe kürzer wiederholt, gleiches Bild. Eine Angabe ist nicht nachprüfbar (Befund 7) |

Die Aussage im Auftrag und die in `SATZ.md` stimmen überein. `SATZ.md` sagt zusätzlich: Der Zustand ohne Infektion ist bei R0 ≤ 1 stabil und bei R0 > 1 nicht stabil. Auch das ist bewiesen.

## Befunde

**1. Tabelle „Was darin steckt“, Zeile Sättigung: Lücke.** Satz 1 und Satz 5(b) in Pull Request 52 erlauben für jedes Städtepaar eine eigene Sättigung g_ij. Der Hauptsatz hat nur g_j, also eine Funktion je
ansteckender Stadt. Unter „Nicht enthalten“ fehlt das. *Zwei Auswege:* g_ij dort ergänzen, oder den Satz mit g_ij aussagen. Das zweite kostet im Beweis nichts: φ_ij = g_ij(y_j)/g_ij(y_j*) liegt ebenso zwischen 1 und v_j,
β_ij = c_i x_i* W_ij g_ij(y_j*), und Schritt 5 und Abschnitt 4 benutzen nur, dass g_ij monoton ist, g_ij(y) ≤ y gilt und die Steigung in 0 gleich 1 ist. In Lean wäre das jetzt billiger als später.

**2. Zeile Impfung: Der Rand γ = 0 fehlt.** Teil A von Pull Request 56 verlangt nur Genesungsrate + Sterberate > 0, erlaubt also γ = 0 bei μ > 0. Der Hauptsatz verlangt γ > 0. Medizinisch unwichtig, gehört aber unter „Nicht enthalten“.
Ebenso ungenau ist Abschnitt 1 mit „Impfung mit beliebiger Rate“ und „Die Raten sind je Stadt frei“: Das gilt nur im Rahmen von Voraussetzung 2, bei ν > γ also mit μR ≤ μI.

**3. Eindeutigkeit ohne (K).** Abschnitt 2 und 6 berufen sich dafür auf Abschnitt 5 und Schritt 5. Dort steht nur lokale Stabilität und Existenz. Die Behauptung stimmt, dieser Schluss fehlt: Für Φ_i(y) = x0_i F_i/(r_i + T_i F_i) und
0 < θ < 1 ist F(θy) ≥ θF(y), also Φ(θy) > θΦ(y). Sind y, ŷ zwei Fixpunkte und ist θ = min ŷ_i/y_i < 1, dann ist ŷ = Φ(ŷ) ≥ Φ(θy) > θy in jeder Stadt, ein Widerspruch. Außerdem gilt die lokale Stabilität nur, wenn g_j in y_j*
differenzierbar ist und alle Raten außer ν positiv sind. Das steht in Abschnitt 5, fehlt aber in Abschnitt 2.

**4. Fall IIa: zwei fehlende Begründungen.**
  - *ρ > 0:* Wäre ρ ≤ 0, dann wegen H(t) = 0 auch f(t) ≤ 0, also te ≤ δ + tρ ≤ δ. Zugleich ist t ≥ r/γ. Zusammen er ≤ δγ, falsch in offenen Städten.
  - *ℓ < 1:* Der angegebene Grund liefert nur A ≥ ℓ. ℓ < 1 folgt so: μS = ρP* + (α − ρ)x* + f z* und R = 1 geben λ = μS/(ρP*) − 1 > −1.

**5. Gewicht w in geschlossenen Städten.** Die Formel w = δγ/(er − δγ) aus Fall I und die Formeln aus Fall II mit ρ im Nenner sind dort 0 im Nenner. Weil P = 1 fest ist, fällt das Glied weg, w = 1 geht. In Lean braucht das eine eigene Festlegung.

**6. Abschnitt 4: „sieht man an den Formeln“.** Ich habe es ausgeführt, es stimmt. Sei M > 0 das Größte, G = r − sγ − λ ≥ 0.

| Größtes Glied | Warum es fällt | Bedingung |
|---|---|---|
| y_i/v_i | wie im Text | K1 η v_i > 1 |
| K1(x̃ + ηy) | Ableitung ≤ −(a + δ/s)M/K1 + (δ/s)M/K2 + y[η(a + δ/s) − δ/s − ηr], und η xF ≤ xF | η ≤ (δ/s)/(a + δ/s), η ≤ 1, K2 ≥ K1 |
| K2 Q | Q' = −λQ − Gy < 0 | λ > 0 |
| −k1 Q | (−Q)' ≤ (−Q)(−λ + G v_i k1) | k1 < λ/(G v_i) |
| −k2 x̃ | x < x0, also xF ≤ r v_i M, dazu −Q ≤ M/k1 und y ≤ v_i M | k2(δ/(s k1) + (δ/s)v_i + r v_i) < a + δ/s |

Die Reihenfolge η, K1, K2, k1, k2 ist widerspruchsfrei. In geschlossenen Städten ist Q = 0, das dritte und vierte Glied sind dort nie das Größte und positiv. Weil das Maximum einen Knick haben kann, braucht der Schluss die einseitige Ableitung und
ein LaSalle-Argument: Auf der Limesmenge ist das Maximum konstant, also 0.

**7. Abschnitt 6, lineare Optimierung.** Das Suchprogramm ist nicht abgelegt, die Angabe ist nicht nachprüfbar. Ablegen oder streichen.

## Sind alle Voraussetzungen genannt und gebraucht?

Genannt sind alle. Eine fehlende habe ich nicht gefunden. Gebraucht werden sie hier:

| Voraussetzung | Wo |
|---|---|
| W irreduzibel | Gewichte c, Ausbreitung in alle Städte, v bei R0 ≤ 1 |
| γ, δ > 0 | κ, D, τ, Fall II, s |
| μS ≤ μI | (K), bei R0 ≤ 1 für r − sγ ≥ λ |
| μS ≤ μR | (K) bei ν < γ, bei R0 ≤ 1 für s ≤ 1. Bei ν ≥ γ und R0 > 1 nicht nötig |
| μR ≤ μI bei ν > γ | τ ≥ 1 in Schritt 3, λ ≤ μR ≤ μI bei R0 ≤ 1 |
| μS > 0 oder geschlossen mit Summe 1 | 1 − s − ℓ > 0 und ℓ < 1, sonst P fest |
| g steigt, g(y)/y fällt | φ zwischen 1 und v, Unterlösung, g(y) ≤ y |

Dass die Voraussetzungen **notwendig** sind, behauptet der Text nicht, und ich habe es nicht untersucht. Beispiele, die alles erfüllen, gibt es in jedem der sechs Städtetypen (exakt, `vdot_exact.py`).

## Nachrechnung

**Schritt 1.** Je Stadt bleibt Σ_j β_ij[φ_j − pφ_j/v_i − v_i + 1]. Mit der Schranke für pφ_j/v_i wird daraus h(φ_j) − h(v_i) − ln p, und −c_i J* ln p ist das erste Glied von E. Spaltensummen gleich Zeilensummen lassen die Netzsumme verschwinden. g_j > 0
für y > 0 folgt aus Steigung 1 in 0 und Monotonie.

**Fall I.** (e + tγ)ρ = er − δγ − γf(t), hier mit f = 0. R = k = 1/(1 − ξ') stimmt damit. ρ > 0, weil f(r/γ) = (er − δγ)/γ > 0 ist, also τ < r/γ. A ≥ s + ℓ läuft auf r(ae − δν) ≥ 0 hinaus.

**Fall II.** (K) ist τ ≤ c, also c > 0 und f(c) ≥ 0. Die drei Unterfälle sind vollständig. In IIa ist γρP* = (er − δγ)z*, also dasselbe w wie in Fall I, und A ≥ ℓ ist wieder r(ae − δν) ≥ 0. C stimmt Glied für Glied. Die erste Abschätzung lässt genau
b(q − 1)²/q + h(1/b) ≥ 0 weg. Bei λ < 1 bleiben h(1/π) und h(1/b) mit positivem Vorfaktor, danach erzwingt das letzte Quadrat in (2) auch u = 1.

**Fall IIc.** σu + χp ≤ π heißt tz + (1 − ν/γ)x ≤ P. Für π > 2 genügt π ≤ 2(π − 1). Für π ≤ 2 bleibt χ²b²/(4σ) + χb²/4 < 1/(2σ), verfügbar ist 2/(σπ) ≥ 1/σ. Das deckt auch π < 1.

**Schritt 4.** Ein Start mit x_i = 0 oder z_i = 0 wird sofort positiv, auch in geschlossenen Städten: Aus y_i > 0 folgt z_i > 0, daraus x_i > 0. Die Infektion erreicht jede Stadt, weil g_j(y_j) > 0 ist.

**Schritt 5.** Für den Perron-Vektor w von x0_i W_ij/r_j gilt v_j = w_j/r_j mit q = R0. Der Fixpunkt über εv ist wegen der Irreduzibilität überall positiv, und x = x0·r/(r + TF) > 0.

**Abschnitt 5.** ae > δν hält die Nullstellen des Nenners von K links. Aus v = 0 folgt x̃ = z̃ = 0, also gibt es keinen übersehenen Eigenvektor.

## Eigene Programme (`pruefungen/code/hauptsatz/`, Ausgaben in `results.txt`)

Ohne Übernahme von Code des geprüften Zweigs. `sh run_all.sh`, etwa 80 Sekunden.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `symbolic.py` | 18 Formeln, darunter (1), (2), Fall I, C, Q', Re K | alle richtig | – |
| `vdot_exact.py ok` | Vorzeichen von V' **exakt in Brüchen**, 6.000 Netze, 78.000 Zustände, alle Städtetypen gemischt, auch y bis 10^-9 und dicht am Gleichgewicht, Sättigung mit Knick und Plateau | V' < 0, außer im Gleichgewicht | neues Glied weg: 98 von 1.500 Netzen verletzt. Halbiert: 31. κ verdoppelt: 10. g = y²: 989 |
| `vdot_exact.py K` | dasselbe, nur (K) statt 2. | V' < 0, außer im Gleichgewicht | wie oben |
| `city_min.py` | E ≥ 0 für eine Stadt direkt aus der Definition, 7,6 Mio. Zustände, danach Abstieg von den knappsten, 60 Stellen | nie negativ | w halbiert, κ mal 1,5, (K) verletzt: jeweils negativ |
| `threshold.py max` | Abschnitt 4 mit den Konstanten aus Befund 6, 3.000 Netze, R0 = 1 und kleiner | das größte Glied fällt immer | K1 zu klein: 555 Netze verletzt. μR > μI bei ν > γ: 315 |
| `threshold.py local` | Abschnitt 5, 30.000 Netze mit beliebigen Sterberaten | alle stabil | Steigung bis zum Dreifachen: 9.394 instabil |
| `threshold.py run` | 400 Verläufe, R0 von 0,9 bis 30, die Hälfte mit nur 10^-8 Infizierten in einer Stadt | alle am vorhergesagten Ziel | – |

Alles außer `symbolic.py` ist Stichprobe, also Hinweis und kein Beleg. Die Kontrollen zeigen, dass Zufallszustände kleine Fehler nur mäßig oft finden. Das Urteil stützt sich auf die Handrechnung.
Die Kontrolle „μR > μI“ zeigt nur, dass **dieser Beweis** dort versagt, nicht der Satz.

## Nicht geprüft

Neuheit, die Beweise in den Pull Requests 52, 56 und 57, der Lean-Code zum Hauptsatz und die lineare Optimierung aus Abschnitt 6. Als bekannt benutzt: Existenz und Eindeutigkeit von Lösungen bei Lipschitz-stetiger rechter Seite, Perron-Frobenius, LaSalle,
Knaster-Tarski. Ihre Voraussetzungen sind erfüllt. Kein Mathematiker hat Beweis oder Prüfung gelesen.
