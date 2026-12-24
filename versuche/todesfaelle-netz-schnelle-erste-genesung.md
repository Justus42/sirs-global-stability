# Netzsatz mit Todesfällen: verworfene Ansätze und der offene Rest

Stand 24.12.2026. Zu `verallgemeinerung/todesfaelle-netz/SATZ.md`, Bezeichnungen von dort. „Verletzt“ heißt: Die Hilfsfunktion taugt nicht. Über das Modell selbst sagt das nichts.

| Ansatz | Woran er scheitert |
|---|---|
| U₀ = C·z*·h(ζ), umskaliert | Ungleichung verletzt, die Steigung g muss beschränkt bleiben |
| ζ > 1, n < ℓ: g = p·m/(1 + m) für alle m | verletzt bei μ nahe 1, z* nahe 0, ℓ groß, ζ groß, s knapp über 1, N nahe 0. Deshalb für m > 1 die Form 1 − 1/(2m) |
| ζ < 1, n < ℓ: Sprung auf g = 1 − 1/ζ, sobald bϱ ≥ 1 | verletzt bei δ nahe 0, z* sehr groß, ψ nahe 1, N nahe 0. Deshalb der zweite Zweig (bϱ − 1)/n |
| ν > 0 und η > 0 in derselben Stadt | S' bekommt das weitere Glied −φ'η/(δ + η)·n·u (φ' = φ/ρ). Die Funktion des Satzes ist bei starker Impfung verletzt: für n ≤ ℓ ab etwa n = 94 (κ nahe 0, viele Infizierte, s und ζ < 1), für n > ℓ schon bei kleinem n. Der Verlust wächst wie n, die Reserve L nur logarithmisch. S + n statt S hilft oft, nicht immer. Örtlich (Frequenzbereich) kein Hindernis gefunden |
| κ̂ > γ̂ mit Todesfällen, also (B) verletzt | In Lemma 1 wechselt κ − 1 das Vorzeichen, die Reserve L deckt die Kosten nicht mehr. Die eigene Funktion aus [K] wurde hier nicht vollständig auf den Fall mit Todesfällen übertragen. Mit einer anderen Funktion inzwischen zum größten Teil gelöst: Bedingung (D) in `verallgemeinerung/todesfaelle-netz-schnelle-genesung/SATZ.md` (Pull Request 195, behauptet). Der Rest steht in `verallgemeinerung/todesfaelle-netz-gesamt/SATZ.md`, Abschnitt 7 |

**Lehre:** Die zweite und dritte Zeile hatten Zufallstests mit Millionen Zuständen bestanden. Gefunden wurden die Verletzungen beim Ausschreiben des Beweises. `attack.py` prüft beide Stellen jetzt gezielt, mit den alten Fassungen als Kontrolle.
