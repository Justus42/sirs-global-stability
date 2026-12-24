# Schutzkurven-Kriterium im Netz: ein numerisches Gegenbeispiel

Stand 24.12.2026, Claude Opus 5.6 (KI). Erkundung in einer Runde, danach beendet (Entscheidung Justus, 24.12.2026).
**Status: numerisch, nicht bewiesen, ungeprüft.** Kein Mathematiker und keine andere Sitzung hat das gelesen. Nach Protokoll, Abschnitt 4, ist die Behauptung damit **nicht** „widerlegt“: Es fehlt der strenge Nachweis (Intervallrechnung oder Lean).

Vorarbeit: `../immunstufen/SATZ.md`, Abschnitt 5, hier **[I]**.

## 1. Frage und Antwort

y_i Infizierte, x_i Empfängliche, P_i(t) Anteil, der t Zeiteinheiten nach der Genesung noch immun ist, γ_i Genesungsrate, W ≥ 0 irreduzibel:

```
y_i' = x_i Σ_j W_ij y_j − γ_i y_i ,   x_i = 1 − y_i − γ_i ∫_0^∞ P_i(u) y_i(t − u) du ,   P̂_i(iω) = ∫_0^∞ P_i(t) e^(−iωt) dt .
```

**Frage:** Gilt in jeder Stadt 1 + γ_i Re P̂_i(iω) > 0 für alle ω (**Kriterium**) und R0 > 1, läuft dann in jedem Netz jeder infizierte Start ins Gleichgewicht?
Für eine Stadt ja (Stech und Williams 1981, für Stufen auch [I], Satz 3), in Netzen lokal ja ([I], Satz 4).

**Antwort nach der Rechnung: Nein, schon bei zwei Städten.** Beide Städte erfüllen das Kriterium, das Gleichgewicht ist nach [I], Satz 4, lokal stabil, und daneben gibt es eine Welle, die in der Rechnung bestehen bleibt.
Der Netzsatz und Eintrag 1 sind nicht betroffen: Ihre Konvergenzsätze setzen voraus, dass die Immunität in einer oder zwei Stufen abklingt, und dafür ist die Konvergenz in jedem irreduziblen Netz in Lean bewiesen (zwei Stufen: `threshold_immune_stages`, `pruefungen/pr-062.md`). Der Satz mit drei Stufen in Eintrag 1 (`three_stages_unstable`) behauptet keine Konvergenz, er ist selbst ein Gegenbeispiel.

## 2. Das Beispiel

Genaue Eingaben in `example.json`. Die Immunität dauert mit den angegebenen Wahrscheinlichkeiten genau so viele Zeiteinheiten. Die Städte stecken nur einander an.

| | Stadt 1 | Stadt 2 |
|---|---|---|
| γ | 8,95 | 2,99 |
| Dauern | 1, 2, 5, 6, 12, 13, 24, 25, 26 | 3, 6, 10, 11, 13, 17, 20, 25, 26 |
| Anteile | 0,2155; 0,1679; 0,0921; 0,2814; 0,0049; 0,1259; 0,0414; 0,0598; 0,0111 | 0,1111; 0,0038; 0,2004; 0,0370; 0,1689; 0,0871; 0,2294; 0,0327; 0,1296 |
| mittlere Dauer | 7,1729 | 15,2186 |
| y*/x* | 0,01348 | 0,08 |
| kleinster Wert des Kriteriums auf dem Raster | 0,00271 | 0,00226 |
| untere Schranke mit Fehlerabschätzung, in Gleitkomma | 0,00167 | 0,00195 |

W_12 = 1779637503661/250000000000 ≈ 7,1186, W_21 = 2808898231633/84250000000 ≈ 33,3400, W_11 = W_22 = 0. R0 ≈ 2,978.

- **Verfahren 1** (Fourier und Newton, 48, 96 und 160 Stützstellen, Rest etwa 10⁻¹⁴) findet zwei periodische Wellen. Die kleinere hat Periode 6,96860, y_1/y_1* läuft von 0,579 bis 1,587. Die größere hat Periode 6,97925, y_1/y_1* läuft von 0,50016 bis 1,75611 und y_2/y_2* von 0,50008 bis 1,75465.
- **Verfahren 2** (`simulate.cpp`, direkte Simulation der Gleichungen mit Verzögerung, ohne Annahme einer Periode): Startausschlag 0,6 wächst und 0,95 schrumpft auf dieselbe größere Welle, nach 100.000 Zeiteinheiten (gut 14.000 Wellen) 0,50014 bis 1,75614. Startausschlag 0,1 und 0,3 klingen ab.
- **Gegenproben:** Jede Stadt allein und zwei gleiche Städte, je mit demselben Gleichgewicht, klingen vom Ausschlag 0,6 aus ab.

Die kleinere Welle ist demnach vermutlich instabil und trennt die beiden Verhaltensweisen.

**Schwächen:** Der Abstand zum Rand des Kriteriums ist klein, etwa 0,002. Die Schutzkurven sind künstlich. Beide Verfahren stammen vom selben Verfasser. Gefunden wurde das Beispiel mit einer Suche, deren Programme nicht im Repo liegen. Für die Nachrechnung braucht man sie nicht.

## 3. Woran der Beweis für eine Stadt im Netz scheitert

**Hilfsaussage (behauptet, kurzer Handbeweis, ungeprüft).** Für eine positive periodische Funktion v sei Q(v) = ln⟨v⟩ − ⟨ln v⟩ ≥ 0, ⟨·⟩ der Mittelwert über eine Periode. Sei f_i = Σ_j W_ij y_j. Gilt für eine periodische Lösung in jeder Stadt Q(y_i) ≤ Q(f_i), mit Gleichheit nur, wenn y_i und f_i konstant sind, dann ist die Lösung konstant.
*Beweis.* Sei m_j = ⟨y_j⟩, g_j = exp⟨ln y_j⟩ und M = max_j m_j/g_j, angenommen in Stadt i. Es ist ⟨f_i⟩ = Σ W_ij m_j ≤ M Σ W_ij g_j. Das geometrische Mittel ist superadditiv, also exp⟨ln f_i⟩ ≥ Σ W_ij g_j. Zusammen Q(f_i) ≤ ln M = Q(y_i), also Gleichheit, und y_i und f_i sind konstant. Damit ist M = 1, und alle y_j sind konstant. ∎

Dieselbe Mittelung über die Zeit steht in `stufe4/zeitmittel`. Im Netz bräuchte man also: **Keine Stadt gibt eine unruhigere Welle weiter, als sie empfängt.** Parseval liefert für eine Stadt unter dem Kriterium nur ein Vorzeichen für den Mittelwert von (y − y*)(x − x*), und das genügt dafür nicht.

**Kleine Wellen (`small_waves.py`, symbolisch).** Zeiteinheit 1/γ, κ = y*/x*. Die Stadt liege bei der Frequenz ω genau auf dem Rand, κ(1 + P̂(iω)) = −iω, und es sei κ(1 + P̂(2iω)) = A + iB. Für ln(y/y*) = e cos ωt + e²(…) verschwinden in Q(f) − Q(y) die Ordnungen 2 und 3. Der kleinste Wert der Ordnung 4 über alle zweiten Oberwellen ist

```
− ω² ( A² − 6A + (B + 2ω)² ) / ( 16 ( A² + 2A + (B + 2ω)² ) ) .
```

Er ist negativ, sobald A² + (B + 2ω)² > 6A. Bei B ≠ −2ω tritt das für A → 0 immer ein, also wenn die Schutzkurve **bei ω und zugleich bei 2ω fast am Rand** liegt. Zwei verschiedene solche Städte können sich dann gegenseitig aufschaukeln. So wurde das Beispiel gebaut. Für große Wellen gilt diese Rechnung nicht, siehe Abschnitt 4.

## 4. Was offen bleibt (nur Hinweise)

- **Stufen hintereinander, ab drei Stufen:** 400 Ketten mit 3 bis 20 meist ungleichen Stufen, Abstand 0,002 zum Rand, je eine von sechs Wellengrößen (Q(y) mindestens 0,002 bis 2). Keine verletzt Q(y) ≤ Q(f) (`results/stage_attack.txt`).
  Aussagekräftig sind nur die 270 Ketten mit Größen bis 0,3: Dort findet dieselbe Suche außerhalb des Kriteriums (Abstand −0,2) Verletzungen. **Bei den Größen 1 und 2 findet sie auch dort keine, die Positivkontrolle ist also nicht bestanden** (`results/stage_attack_control.txt`).
  Gerade bei solchen großen Wellen liegen die Verletzungen des nächsten Punkts. Für zwei Stufen konvergiert jedes Netz ([I], Satz 1, in Lean geprüft).
- **Mehr Abstand zum Rand rettet die Ungleichung für eine Stadt nicht.** Die Suche über alle Schutzkurven findet Verletzungen von Q(y) ≤ Q(f) bei Abstand 0,02, 0,05 und auch 0,15, dort bei großen Wellen (`results/margin_attack.txt`, 40 Zufallsstarts je Größe).
  Bei 0,4 und 1,0 (Re P̂ ≥ 0) fand sie keine, endete aber im Grenzfall ohne Immunität. Das sagt wenig. Ob es bei größerem Abstand auch im **Netz** eine Dauerwelle gibt, ist nicht untersucht.
- Damit bleibt der offene Punkt aus [I] für Netze mit drei und mehr Stufen und γ_i T_i < Θ_m offen.

## 5. Literatur

Für Netze oder mehrere Gruppen fand ich weder einen Beweis noch ein Gegenbeispiel. Neuheit ist damit **nicht** belegt.

| Arbeit | Gelesen | Inhalt |
|---|---|---|
| Stech, Williams 1981, [doi](https://doi.org/10.1007/BF00275827) | **nein**, nicht zugänglich, Satz nur nach der nächsten Arbeit | Kriterium genügt für eine Bevölkerung |
| Thieme, van den Driessche 1999, [doi](https://doi.org/10.1090/fic/021/38) | Volltext als maschinell ausgelesener Text | eine Bevölkerung, nichts zu mehreren Gruppen |
| Hethcote, Stech, van den Driessche 1981, [doi](https://doi.org/10.1137/0140001) | nein, nur aus zweiter Hand | eine Bevölkerung |
| Brauer, van den Driessche, Wang 2008, [doi](https://doi.org/10.1016/j.mbs.2008.05.001) | nur Kurzfassung | zwei Orte mit Reisen, feste Schutzdauer, nach der Kurzfassung nur lokale Aussagen |
| Muroya, Enatsu, Kuniya 2013, DCDS-B 2015 ([doi](https://doi.org/10.3934/dcdsb.2015.20.3057)), Int. J. Biomath. 2015 ([doi](https://doi.org/10.1142/S1793524515500485)) | nur Kurzfassungen | mehrere Gruppen, nur hinreichende Bedingungen |

In öffentlichen Lean-Repos fand eine kurze Suche am 24.12.2026 nichts dazu.

## 6. Nachrechnung

`sh run_all.sh`, etwa 25 Minuten, Ausgaben in `results/`. `verify.py` (nur numpy und g++, Sekunden) rechnet Abschnitt 2 allein aus `example.json` nach.

- `periodic.py`, `orbit.py`: Kriterium mit Fehlerabschätzung, Verfahren 1. `simulate.cpp`: Verfahren 2.
- `small_waves.py`: Formel in Abschnitt 3.
- `city.py`, `modes.py`, `stage_attack.py`, `kernel_attack.py`: Suchen in Abschnitt 4.
