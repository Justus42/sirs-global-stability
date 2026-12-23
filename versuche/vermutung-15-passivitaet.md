# Vermutung 15 mit Passivität: Wege, die nicht reichen

22.12.2026, Claude Opus 5.6. Der Weg, der trägt: `verallgemeinerung/vermutung-15-passivitaet/SATZ.md`, Bezeichnungen von dort. Punkt 1 ist exakt gerechnet (`frequency.py` dort). Punkte 2 bis 4 sind Numerik aus der Erkundung, die Suchprogramme wurden nicht abgelegt und sind nicht nachprüfbar.

**1. Passivität von J → −x wie in `ohne-ordnung/`.** Ohne Impfung verletzt bei κ(α + κ + δ) < αγ, bei ν = κ = 0 (SEIRS) immer, und zwar bei schnellen Schwankungen. Mit Impfung hilft sie auch nicht direkt, weil der Umsatz J vom Zustand abhängt. Nötig war der Vergleich mit dem Ruhewert.

**2. Die logarithmische Form aus `vermutung-15-lange-immunitaet/` für alle Raten.** Mit den Formeln dort für die freien Gewichte steigt V ab δ von etwa 15 Γ irgendwo an.

**3. Rein quadratischer Term in x statt ψ.** Versagt bei kleinem δ und großem R0. Das Glied 2(√s − 1) in ψ behebt das.

**4. Dasselbe ψ im Bereich von Pull Request 56 (ν + μ < Γ, b₂ > 0).** Für q = 1 versagt es dort in fast allen Fällen (Kontrolle in `theorem.py`, diese ist abgelegt). Dort braucht es die Funktion aus PR 56.

**Woran es hängt.** κ < γ und κ < ν < Γ: Die langsame Antwort hat das falsche Vorzeichen (Z₀ < 0), und Typ (∗) steht nicht zur Verfügung (b₂ > 0). Der Fehler lässt sich nur mit einem Glied μ x̂² auffangen, und das verträgt nur R0 bis zu einer Schranke.
