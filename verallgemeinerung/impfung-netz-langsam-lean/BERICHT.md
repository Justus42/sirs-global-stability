# Vermutung 15 für Städtenetze unter Bedingungen, in Lean: Probelauf

> **Überholt am 23.12.2026:** Der volle Beweis steht inzwischen in Lean (`networkTheorem`, `ratesTheorem`), Beschreibung in `BEWEIS.md`. Dieser Bericht gibt den Stand des Probelaufs wieder. Berichtigt sind nur zwei Schreibfehler im Abschnitt „Die Funktion ohne Knicke“, die Definitionen von q und G (gefunden in `pruefungen/pr-158.md`, Pull Request 159).

Stand 23.12.2026, Claude Opus 5.6 (KI). Status: **behauptet**, der Satz über das Netz ist in Lean **nicht** bewiesen. Grundlage ist der Handbeweis `verallgemeinerung/impfung-netz-langsam/SATZ.md` (Pull Request 153, Stand `2d18d75`), Bezeichnungen und Abschnittsnummern von dort.

## Ergebnis

1. **Die Knicke sind kein Hindernis mehr.** Die Hilfsfunktion je Stadt lässt sich durch eine stetig differenzierbare ersetzen. Die Bedingungen (d), (e), (e') bleiben dieselben. Der vorhandene Konvergenzsatz (`SIRS/Dynamics/Convergence.lean`) muss nicht erweitert werden.
2. **Die Ungleichung je Stadt für langsame Impfung (ν ≤ 1) steht vollständig in Lean**, also Abschnitte 6, 7 und 8a, nicht nur ein Teil davon.
3. **Die Zielaussage ist in Lean formuliert**, mit einem Beispiel, das alle Voraussetzungen erfüllt.
4. **Geschätzter Rest: 1.300 bis 2.000 Zeilen.** Das ist eine Schätzung, kein Messwert.

## Die Funktion ohne Knicke

Einheiten wie im Handbeweis: Γ = 1, a* + y* = 1, Q = z − z*, q = −Q/z*, c₀ = b/(ℓR), g₀ = 1 − c₀, b = 1 + n = δz*. Die Funktion S(z) ist durch ihre Ableitung festgelegt:

| Bereich | Handbeweis | hier |
|---|---|---|
| Q > 0 | Steigung ρQ, springt bei Q = 1 auf 0 | ρ · min(Q, 1) |
| Q < 0, (1 + n)q ≤ 1 | −c₀ q/(1 − q) | unverändert |
| Q < 0, (1 + n)q > 1 | −c q/(1 − q), c springt auf 1 | −c q/(1 − q) mit c = 1 − g₀(1 − q)/(nq) |

- In geschlossener Form: S = c₀ · G(z; z*) + (g₀(1 + n)/n) · G(z; n/δ) + ρ · r(z − z*). Dabei ist G(z; m) = z − m − m ln(z/m) unterhalb von m und 0 darüber, r(t) = t²/2 bis t = 1, danach t − ½.
- Rechts genügt die Abschätzung bei Q = 1, weil der Verlust danach mit Q nicht kleiner wird.
- Links ändert sich der Beweis von Lemma 4: Das Produkt, um das es geht, ist konkav in g₀. Es reichen g₀ = 0 und g₀ = 1.
- **Die Schranke x ≤ X wird für ν ≤ 1 nicht gebraucht.** Lean setzt sie nicht voraus.

## Was in `lean/SIRS/VaccinatedNetwork/` steht

| Datei | Inhalt | Zeilen |
|---|---|---|
| `Storage.lean` | S ist differenzierbar mit stetiger Ableitung, hat ein strenges Minimum bei z* und beschränkt z nach unten (`hasDerivAt_storage`, `storage_pos`, `storage_lower`) | 203 |
| `Deficit.lean` | Fall Q < 0 (`DeficitData.deficit_pos`) | 542 |
| `City.lean` | Lemma 2, Fall Q > 0 mit (e), Zusammenfassung `Units.Valid.loss_pos` | 654 |
| `Statement.lean` | Modell, R0, Bedingungen (d), (e), (e'), Zielaussagen `NetworkTheorem` und `RatesTheorem` | 158 |
| `Conditions.lean` | (d) mit ν + μ ≤ Γ liefert (e), (e') liefert (e), Übersetzung der Raten in die Einheiten der Ungleichung | 254 |
| `Example.lean` | ohne Impfung ergibt sich das vorhandene Modell; Ring aus drei Städten mit Impfung erfüllt (d) und R0 > 1 | 96 |

`Params.Valid.loss_pos` ist die Ungleichung in den Bedingungen der Zielaussage: Unter (e) ist der Verlust in jedem Zustand außer dem Gleichgewicht positiv. Kein `sorry`, nur die drei üblichen Axiome.

**`NetworkTheorem` und `RatesTheorem` sind nur Definitionen.** Sie sagen, was zu beweisen ist. Lean behauptet sie nirgends.

**Umfang der Zielaussage:** endlich viele Städte, alle Raten je Stadt verschieden, α, δ und γ + μ positiv, alle übrigen Raten ≥ 0, Netz unzerlegbar, R0 > 1. Jede Stadt erfüllt (d) oder (e), verschiedene Städte dürfen verschiedene Bedingungen erfüllen. Nicht enthalten: der Fall R0 ≤ 1 und die älteren Bedingungen aus `impfung-netz/SATZ.md`.

## Nachgerechnet mit Zufallszahlen (kein Beweis)

`sh run_all.sh`, etwa 7 Sekunden, Ausgaben in `results/`:

- Langsame Impfung unter (e): 5,2 Millionen Zustände, kein Verstoß, auch weit oberhalb von x = X. Ist (e) verletzt, findet das Programm Verstöße, 4.187 in 1,8 Millionen.
- **Schnelle Impfung (ν > 1) unter (d) mit derselben Glättung** (c = 1, Steigung rechts ρ · min(Q, 1) mit ρ = δ²/(nR)): 7,0 Millionen Zustände, kein Verstoß. Das ist in Lean noch nicht bewiesen.
- Ganzes Netz: V' direkt aus dem Modell gerechnet gegen −Σ cᵢJᵢ* · Verlustᵢ, 2,4 Millionen Zustände auf 600 Netzen, kein Verstoß. Mit falschen Gewichten entstehen Verstöße.
- Kontrollen ohne S oder mit einem falschen S schlagen jeweils an.

## Was die vorhandenen Bausteine tragen

- **Unverändert:** `Dynamics/Convergence.lean` und `stable_of_antitone` für Konvergenz und Stabilität; aus `TwoStage` die Gewichte je Stadt und die Umrechnung von R0 auf ein Gleichgewicht.
- **Als Vorlage, mit Anpassung:** aus `TwoStage` der Infektionsteil der Hilfsfunktion und seine Ableitung; Existenz und Positivität der Lösungen aus `TwoStage/Dynamics.lean` und `VaccinatedStages/Dynamics.lean`; das Gleichgewicht aus `Unified/Equilibrium.lean`.
- **Kaum:** `VaccinatedStages`. Die Ungleichungen dort nutzen, dass alle Ansteckungen aus derselben Stadt kommen. Im Netz gilt das nicht.

## Was fehlt

| Teil | Schätzung in Zeilen |
|---|---|
| Ungleichung je Stadt für schnelle Impfung (Lemma 3, Rest von Abschnitt 8) | 150 bis 250 |
| Infektionsteil über das Netz (Lemma 1) und V' ≤ −Σ cᵢJᵢ* · Verlustᵢ | 350 bis 550 |
| Lösungen: Existenz, Eindeutigkeit, Positivität | 250 bis 350 |
| Gleichgewicht und R0 mit Impfung | 200 bis 300 |
| Beschränktheit der Niveaumengen, Zusammensetzen, Stabilität | 350 bis 550 |

Zusammen 1.300 bis 2.000, dazu die 1.907 vorhandenen. Der Handbeweis schätzte 2.500 bis 4.000 für alles. Wir landen also eher am oberen Ende davon.

## Was noch riskant ist

1. **Niveaumengen (mittel).** Der Konvergenzsatz verlangt, dass sie kompakt sind und im erlaubten Bereich liegen. Zwei Stellen passen nicht direkt auf die Vorlagen: Bei Geburten wird in z̃ = z + μ/δ gerechnet, der Logarithmus hält z daher nicht von 0 fern. Und steckt die zweite Stufe einer Stadt niemanden an, ist ihr Gewicht 0, dann muss das logarithmische Glied aus Lemma 1 allein y kontrollieren.
2. **θ = 1 in Lemma 1 (gering).** Dort gilt eine andere Formel, es braucht eine Fallunterscheidung.
3. **Schnelle Impfung (gering bis mittel).** Dort braucht der Beweis x ≤ X. Nach meiner Rechnung auf dem Papier reicht x ≤ (1 + ε)X, was aus x' ≤ A(X − x) nach endlicher Zeit folgt. Dieses Argument ist nicht in Lean und nicht gegengelesen.
4. **Zielaussage (gering).** Niemand außer mir hat sie bisher mit dem Handbeweis verglichen. Das sollte vor dem vollen Bau geschehen.

Empfehlung aus Sicht dieses Teils: Der volle Bau ist machbar. Als Erstes Punkt 1, dann der Infektionsteil.

## Verworfene Übergänge

`versuche/impfung-netz-langsam-lean.md`.
