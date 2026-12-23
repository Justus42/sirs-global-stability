# Hauptsatz ohne Ordnung der Sterberaten, R0 > 1: was nicht geht

22.12.2026, Claude Opus 5.6. Was trägt, steht in `verallgemeinerung/ohne-ordnung/SATZ.md`, Bezeichnungen von dort. Alles hier ist Numerik oder Überschlag. Suchprogramme zu 1, 3, 4 und 5 sind nicht abgelegt, diese Punkte sind also **nicht nachprüfbar** und nur Hinweise für den nächsten Versuch.

1. **G(x) + G(y) + Φ(x + y, z) ohne (K).** Lineare Optimierung auf Zustandsgittern: Bei Raten, die um etwa den Faktor 5 streuen, fand sie in 61 von 62 Fällen eine quadratische Form Φ, bei Faktor 12 in 48 von 51. In den vier übrigen Fällen ging es mit mehr Gliedern. Eine Formel dafür fand ich nicht.
   Geprüft wurde nur auf endlich vielen Gitterpunkten, und nicht getrennt danach, ob (B) dort schon gilt.
2. **Dieselbe Bauform für alle Raten.** Unmöglich, siehe SATZ.md, Abschnitt 6 (`limit.py`). Im Grenzfall μI = μR viel kleiner als μS, beide viel kleiner als γ, δ, versagt sie nach grober Rechnung zwischen μS/μI = 15 und 30.
3. **Anderer Vergleich zwischen den Städten**, s(φ) − s(v) mit einem anderen konvexen s statt h, zum Beispiel s = v + 1/v − 2. Das trägt in dem Beispiel, versagt aber bei anderen Raten (Infizierte sterben sehr schnell). Dort ist im Grenzfall s = h sogar erzwungen (Überschlag).
   Ein festes s für alle Städte und alle Raten gibt es danach wohl nicht. Netze, die beide Sorten Städte mischen, brauchen einen Beweis, der nicht Stadt für Stadt geht.
4. **Zeitmittel** wie in `stufe4/zeitmittel`, Ungleichung exp(Mittel von ln x)·Mittel(F) ≥ Mittel(xF) je Stadt. Hielt in etwa 1.100 zufälligen Raten mit sechs Phasen je Periode bis auf einzelne Ausreißer, die ich für Rundung halte und nicht nachgeprüft habe.
   Nach Überschlag versagt sie trotzdem im Grenzfall aus 2, wenn der Verlauf lange auf zwei verschiedenen Höhen der Stadtgröße verweilt.
5. **Gegenbeispielsuche.** Periodische Verläufe in Ringen und allgemeinen Netzen mit 3 und 6 Städten, dabei Raten, Netz und Wellenform zugleich verändert: keine Dauerwelle gefunden. Vorsicht: Bei sehr langsamen Vorgängen wird der Restfehler von selbst klein. Deshalb wurde verlangt,
   dass die Welle in jedem Umlauf um 5 % wächst. Dann blieb der Fehler überall deutlich über null.

**Idee für den Rest.** Im Grenzfall aus 2 bleibt nur die Stadtgröße als langsame Größe übrig. Ist μS > μI = μR, dann fördern sich die Städte dort gegenseitig (kooperatives System), und bei nur einem Gleichgewicht laufen die Verläufe hinein. Das spricht für den vollen Satz.
Offen ist, wie man diese Ordnung mit der Funktion aus dem Hauptsatz verbindet.
