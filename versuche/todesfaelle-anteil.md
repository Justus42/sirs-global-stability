# Ansteckung nach Anteil mit Todesfällen: Funktionen, die nicht gehen

22.12.2026, Claude Opus 5.6. Der Weg, der trägt: `verallgemeinerung/todesfaelle-anteil/SATZ.md`, Bezeichnungen von dort. Nur Numerik, kein Nachweis der Unmöglichkeit. Suchprogramme nicht abgelegt.

1. *Glied in N allein, ohne S.* Das Glied (ν*/d)·G(N/N*, 1) gleicht ν gegen i richtig aus, lässt aber −(ρ − ρ*)·S'/S übrig, und das hat kein festes Vorzeichen.
2. *Glied in S mit festem Gewicht, c·G(S*/S, 1), statt des Integrals über ρ_0.* Trägt in 398 von 400 Zufallsfällen und scheitert, wenn d sehr groß gegen γ ist (Faktor 500 und mehr). Das Gewicht muss von S abhängen.
3. *Lineares statt logarithmisches Glied in ρ* (δ(ρ − ρ*) statt δρ*(1 − ρ*/ρ)). Scheitert in 13 von 400 Fällen, meist bei kleinem ρ.
4. *Glied so gewählt, dass der Verlust in σ überall null ist* (Ableitung nach σ verschwindet bei σ = 1). Scheitert, sobald ν + δρ kleiner als J wird, also bei wenigen Immunen.

Hilfreich war: lineare Optimierung mit wenigen Grundfunktionen (ρ, ln g, ln S, 1/S, N). So wurde sichtbar, dass feste einfache Bausteine reichen.
