# Schutzverläufe, die sich immer einpendeln: was nicht ging

26.12.2026, Claude Opus 5.6 (KI). Bezeichnungen und was trägt: `verallgemeinerung/schutzverlauf-klasse/SATZ.md`.

**Aufgegeben:**

- **⟨J/S⟩ ≥ ⟨J⟩⟨1/S⟩ über Satz 1 hinaus.** Trägt den Beweis, wenn 1/P̂ eine Bernstein-Funktion ist. Für konvexe P (etwa max(1−t, 0)) und für allmähliche Kurven bei sehr großem F numerisch falsch. Man muss auf ⟨J/S⟩·exp⟨ln S⟩ ≥ ⟨J⟩ ausweichen.
- **⟨J q(S)⟩ ≤ ⟨J⟩⟨q(S)⟩ für jedes steigende q bei konvexem P.** Numerisch falsch. In den Rechnungen hier hielt sie für q = ln, sie ist aber auch dort falsch (`versuche/schutzkurven-ungleichung.md`).
- **Aus Re P̂ ≥ 0 allein über Bochner zu (∗).** Gibt nur ⟨J/S⟩⟨S⟩ ≥ ⟨J⟩, zu schwach, weil exp⟨ln S⟩ ≤ ⟨S⟩.
- **Allmählicher Verlust über ⟨ln S⟩ ≥ ln s(⟨F⟩)**, s(F) die Empfänglichkeit im Gleichgewicht. Scheitert schon in zweiter Ordnung um das Gleichgewicht.
- **Kriterium nur mit der mittleren Schutzkurve bei allmählichem Verlust.** Falsch: 1 − e^{−a²} bei jedem Menschen verletzt die lokale Bedingung (Gleitkomma), dieselbe mittlere Kurve mit plötzlichem Verlust nicht.

**Falsche Treffer in der Suche:** glatte Verläufe auf grobem Raster (Spitzen auf einem einzigen Stützpunkt) und abgeschnittene hohe Alter bei kleinem F. Beides gab „Verletzungen“ sogar im bewiesenen exponentiellen Fall. Abhilfe: exakte Stöße statt Raster, geometrischer Abschluss des Altersrests.

**Offen** (Stand Runde 16, (∗) gilt nicht für alle P mit Re P̂ ≥ 0): (∗) für konvexe P und das gewöhnliche SIRS, und der Schritt von Satz 3 zu einem erlaubten Start, der nicht einläuft.
