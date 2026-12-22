# Zwei Immunstufen: Funktionen, die nicht gehen

22.12.2026, Claude Opus 5.6. Der Weg, der trägt: `verallgemeinerung/immunstufen/SATZ.md`, Bezeichnungen von dort. Alles hier ist Numerik oder Rechnung in erster Ordnung. Die Suchprogramme sind nicht abgelegt, diese Suchen sind also nicht nachprüfbar.

**1. G-Funktion mit Gewicht 1 bei x** (wie `erweiterung/SATZ.md` für eine Stufe) und naheliegenden Gewichten bei z_1, z_2, zum Beispiel Z1, Z1 + θY, Z1 + θZ2 oder Z1/X. Bei allen fand die Zufallssuche Zustände, in denen V steigt.
Nötig war das kleinere Gewicht M/(Y + M) bei x.

**2. Gewicht Z1 statt Z1(Y + M)/M im Maßstab der z-Gewichte.** Scheiterte in 192 von 800 zufälligen Gleichgewichten. Etwas kleinere Gewichte als die im Satz (Faktor 0,9 nur bei z_1) trugen in allen 800. Es gibt also Spielraum, aber nicht beliebig viel.

**3. Quadratischer Term in z_1 + z_2 statt G(z_1) und G(z_2).** Nahe am Gleichgewicht passend, weit weg nicht.

**4. Zeitmittel-Ungleichung aus `stufe4/zeitmittel` ohne Reserve.** Für m = 2 in der alten Form verletzt, weil der passende Realteil bei schnellen Schwankungen negativ wird. Derselbe Grund wie bei der Latenzzeit (`latenzzeit-funktionen.md`, Punkt 3).

**5. Beweis von F ≥ 0 durch Rückführung auf s → 1.** Der Grenzfall s → 1 ist schön (ergibt S(3 − S)² ≤ 4), aber für s ≠ 1 zeigt die naheliegende Monotonie in die falsche Richtung. Getragen hat stattdessen: g ist linear in ζ = Z1/M, also nur die Enden prüfen.

**6. Minimum über p ohne die Bedingung p ≤ 1 − t.** Für kleines t ist die Ungleichung dann falsch. Die Bedingung (Vorzeichen von q und 1 − A) wird wirklich gebraucht.
