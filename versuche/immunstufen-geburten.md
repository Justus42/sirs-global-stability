# Zwei Immunstufen mit Geburten: was nicht ging

25.12.2026, Claude Opus 5.6 (KI). Der Weg, der trägt: `verallgemeinerung/immunstufen-geburten/SATZ.md`. Alles hier ist Numerik.

**1. Die Gewichte aus dem Satz ohne Geburten unverändert lassen.** Bei festem Gleichgewicht ist die Stadt-Ungleichung linear in der Geburtenrate, also hätte es genügt, das andere Ende (lebenslange Immunität) mit denselben Gewichten zu prüfen. Dort sind sie falsch: verletzt bei 590 von 1.500 zufälligen Gleichgewichten, auf halbem Weg bei 293 von 1.500 (Programm nicht abgelegt). Direkt aus dem Modell: `check_v.py`, Kontrolle, 28 von 500 Netzen.

**Was stattdessen trug:** Die Gewichte im selben Verhältnis mischen wie die beiden Endfälle. Das Gewicht bei x muss dabei größer werden, die bei z_1 und z_2 kleiner.
