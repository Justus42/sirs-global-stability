# Zwei Infektionsstadien, κ > γ und sehr kurze Immunität: Funktionen, die nicht gehen

22.12.2026, Claude Opus 5.6. Offener Fall aus `verallgemeinerung/infektionsverlauf/SATZ.md`: κ > γ und δκ ≥ γ(α + κ). Nach drei ernsthaften Versuchen abgebrochen.
Nur Numerik und Handrechnung. Die Suchprogramme sind nicht abgelegt, diese Suchen sind also nicht nachprüfbar.

**Warum die beiden Beweise hier enden.** Für κ > γ ist θ < 0, das Logarithmusglied aus Schritt 3 hat dann das falsche Vorzeichen. Und P_1 ≤ δ macht in Schritt 4 ein Gewicht λ_1 ≤ 0.
In beiden Fällen wird V' der dortigen Funktion auch wirklich positiv (Kontrollen in `theorem1.py` und `theorem2.py`).

Gemeinsamer Ansatz der Versuche: die Zurückkehrenden nach zwei Arten trennen (aus dem ersten oder zweiten Stadium genesen), v und w die zugehörigen normierten Verzögerungen von 1 − x, ξ ihre gewichtete Differenz.

1. **Quadratische Funktion.** Gewicht u − 1 und in ξ linearer Zusatz. Gibt für u ≥ 1 eine exakte Summe von Quadraten. Für u < 1 falsch, wenn x* klein und s groß ist, und in der Ecke x, z → 0. Werte bis etwa −10⁶.
2. **Logarithmen mit festen Gewichten** in beiden Arten (Gewichte wie 1/x*, 1/√x*, 2/(1 + x*)). Für jede einzelne Wahl gibt es Raten, bei denen sie nicht passt. Kein Gewicht passt für alle.
3. **Jede Art einzeln behandeln.** Die langsame Art geht explizit. Die schnelle Art verlangt einen Zusatz, der von beiden Größen zugleich abhängt. Getestete Formen (Logarithmus, linear, Pol, Summe aus zwei Funktionen
   einer Variablen) scheitern für x* → 0.

**Was dafür spricht, dass der Satz trotzdem gilt:** Eine lineare Optimierung mit Logarithmen in beiden Arten und einer **freien** Funktion von ξ fand in allen 68 zufälligen Fällen eine passende Funktion, aber keine Formel
dafür. 300 simulierte Netze liefen alle ins Gleichgewicht (`results/hints_open.txt` im Ordner des Satzes).

**Nächste Idee, nicht versucht:** die freie Funktion aus der linearen Optimierung ablesen, zuerst im Grenzfall x* → 0.
