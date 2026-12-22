# Kontakte nach Gruppengröße mit Todesfällen: was offen blieb

22.12.2026, Claude Opus 5.6. Ergebnisse: `verallgemeinerung/gruppengroesse/SATZ.md`, Bezeichnungen von dort. Nur Numerik, Suchprogramme nicht abgelegt.

1. *Zusatzbedingung bei beliebigen Todesraten einfach streichen.* Geht nicht, Beispiele W, B und T.
2. *Globale Stabilität unter Bedingung (6).* Nicht bewiesen. Die Funktion aus `todesfaelle-anteil` hat hier ein Restglied, das von N − N* und w − 1 abhängt. Es ist nur beherrschbar, wenn α klein ist, denn das Gegengewicht (N − N*)²/α wird mit wachsendem α schwächer. Eine neue Bauform wäre nötig.
3. *Gegenbeispiel bei gleichem d und gleichem α in allen Gruppen.* Mit zwei und drei Gruppen durch lokale Suche keines gefunden (je etwa ein Dutzend Starts, das ist wenig). Sind auch γ und ξ gleich, gibt es weder mehrere noch instabile endemische Gleichgewichte (`gruppengroesse-todesraten/SATZ.md`, Satz 6, behauptet). Ob dann jeder Verlauf ins Gleichgewicht läuft, ist offen. Gleiches α allein oder gleiches d allein schützt nicht.
4. *Mehrere Gleichgewichte bei zwei Gruppen mit bevorzugten Kontakten (Δ > 0).* Mehr als ein endemisches Gleichgewicht bei R0 > 1 fand sich in 80.000 Zufallsfällen nicht. Bewiesen ist die Eindeutigkeit nur für Δ = 0.

5. *Eine brauchbare ausdrückliche Schranke an α für jeden Verlauf.* Satz 8 in `gruppengroesse-todesraten/SATZ.md` erlaubt nur α von der Größe d²/r (mal Faktoren in R und ξ).
   Der Verlust durch schwankende Gruppengrößen ist etwa (r/d)·(N − N*)², das Gegengewicht d(N − N*)²·K. K darf höchstens etwa d²/(rα²) sein, sonst überwiegt das gemischte Glied (N − N*)(w − 1). Beides zusammen gibt α ≲ d²/r.
   Ein besserer Wert braucht eine Funktion, in der dieses gemischte Glied nicht mit Cauchy-Schwarz abgeschätzt, sondern aufgehoben wird. Bei festen Kontakten leistet das die Größe N + (α/γ)R, hier fehlt dafür die Kopplung der Gruppen.
6. *Satz 5 auch für Stabilität nutzen.* Geht nicht, unter derselben Bedingung gibt es ein instabiles Gleichgewicht (dort Abschnitt 3, Raten um Faktor 10.000 verschieden).
7. *Suche nach Wellen mit großer gemischter Population oder nach dem größten Realteil.* Findet viel zu hohe Todesraten. Der größte Realteil bleibt an langsamen reellen Eigenwerten hängen, und eine gemischte Population verlässt das kleine Gebiet mit Wellen zugunsten eines breiten lokalen Optimums.
   Brauchbar: Zielgröße Realteil durch Imaginärteil des komplexen Paars, viele voneinander unabhängige Suchen, dann dem gefundenen Punkt zu kleineren Todesraten folgen.
