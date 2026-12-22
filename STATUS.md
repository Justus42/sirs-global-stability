# Status

Eine Bildschirmseite. Führt der Koordinator. Stand 22.12.2026.

- **Stufe:** 2 (langsamer Immunitätsverlust), begonnen. Stufen 0 und 1 sind abgeschlossen.
- **Runden verbraucht:** 2 von 12, Runde 3 läuft
- **Die Vermutung selbst ist offen.** Kein Mathematiker hat die Beweise gelesen.

## Geprüft (Lean-Beweis, von anderer Sitzung nach Abschnitt 4 bestanden)

Überall gilt: W nichtnegativ und irreduzibel, alle γ_i, δ_i > 0, zulässiger Start mit mindestens einer infizierten Stadt.
„Konvergenz“ heißt: Es gibt genau ein endemisches Gleichgewicht, und jede solche Lösung läuft dorthin.

| Satz | Weitere Voraussetzungen | Prüfung |
|---|---|---|
| Konvergenz, zwei Städte | R0 > 1 und δ_i ≥ ¾ γ_i in beiden Städten | `pr-009`, `pr-013` |
| Konvergenz, zwei Städte | Gleichgewicht gegeben, Q-Bedingung: Q_1 + Q_2/4 ≤ 1 und Q_2 + Q_1/4 ≤ 1 (`stufe1/klassisch/SATZ.md`) | `pr-009`, `pr-013` |
| Konvergenz, zwei Städte | Gleichgewicht gegeben, Bedingung B0 oder B (`stufe1/gekoppelt/SATZ.md`); beide verlangen W_11, W_22 > 0 | `pr-010`, `pr-019` |
| Konvergenz, beliebig viele Städte | R0 > 1 und δ_i ≥ γ_i in jeder Stadt | `pr-014` |
| Konvergenz, beliebig viele Städte | R0 > 1 und Bedingung S in jeder Stadt: (γ_i² − δ_i²)(Σ_j W_ij + δ_i) < 2 γ_i δ_i² | `pr-014` |
| Zu jedem zulässigen Start gibt es genau eine Lösung für alle t ≥ 0, sie bleibt zulässig | keine, Raten ≥ 0 genügen | `pr-013` |
| Es gibt ein endemisches Gleichgewicht, beliebig viele Städte | R0 > 1 | `pr-013` |

Dazu aus Stufe 0: V sinkt bei einer Stadt (bekannt, Positivkontrolle), Vermutung in Lean formuliert (`pr-002`).

## Sonst

- **Neuheit** (`literatur/`): Konvergenz bei δ_i > γ_i in jeder Stadt ist im Kern bekannt (Muroya und Kuniya 2014). Beim Rest offen: nichts gefunden,
  aber nicht alle einschlägigen Arbeiten gelesen.
- **Behauptet:** Numerik (`numerik/NOTIZ.md`): Für 2.139 Zufallsnetze mit zwei bis vier Städten passen exakt nachgewiesen keine Gewichte der
  klassischen Bauform. Das trifft nur die Bauform. Simulationen fanden kein Gegenbeispiel (Hinweis).
- **Offen:** langsamer Immunitätsverlust, also Raten außerhalb der Bedingungen oben, schon bei zwei Städten.
- **Offen bei Justus:** nichts
