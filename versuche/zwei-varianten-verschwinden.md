# Zwei Varianten: Netz suchen, in dem beide eindringen können und trotzdem eine verschwindet

24.12.2026, Claude Opus 5.6 (KI). **Gescheitert, nichts gefunden** (Numerik). Nach dem Handbeweis in `verallgemeinerung/zwei-varianten-beide-bleiben/HERLEITUNGEN.md` (Satz 2, behauptet) kann es ein solches Netz nicht geben.

- **Versucht:** 400 Zufallsnetze mit 2, 3 oder 5 Städten, Kopplung bis 10⁻⁶, Immunität bis etwa 10.000 Infektionsdauern, je fünf ungünstige Starts, 80 davon mit Eindringzahl 1,002. Programm: `code/angriff.py` im selben Ordner.
- **Falle 1:** Auf dem Weg zurück kann eine Variante über sehr lange Zeit unter 10⁻¹⁰⁰⁰ liegen. Zu kurze Läufe sehen wie Aussterben aus. Man muss mit Logarithmen rechnen und die Laufzeit an der Wachstumsrate ausrichten.
- **Falle 2:** Abgebrochene Läufe mit „NaN“ fallen durch jeden Größenvergleich und zählen sonst still als „nicht verschwunden“.
- **Was übrig bleibt:** Im Modell bleibt die Variante, kann aber in jeder Welle auf 10⁻²⁹ fallen. Ein Modell mit einzelnen Menschen wäre dafür die richtige Frage, nicht dieses.
