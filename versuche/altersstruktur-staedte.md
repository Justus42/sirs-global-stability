# Altersstruktur in Städtenetzen: was nicht ging

25.12.2026, Claude Opus 5.6 (KI). Was trägt, steht in `verallgemeinerung/altersstruktur-staedte/BEWEIS.md`.

- **„Jede Stadt für sich hat nur ein Gleichgewicht, also auch das Netz.“** Falsch, schon bei zwei gleichen Städten mit lebenslanger Immunität und altersunabhängigen Raten (dort Beispiel 5). Satz C überträgt sich also nicht auf Netze.
- **Den Alterssatz in L¹ oder mit einem Maximum über fast alle Alter kopieren.** Bei nicht trennbaren Kontakten wird das Maximum vielleicht nicht angenommen, dann fehlt die strenge Ungleichung. Abhilfe: Zeilen der Kontakte in einer kompakten Menge (K1) und (K2).
- **Schranke für −p über das Intervall, auf dem y > 2 ist (alter Schritt 2).** Mit Umzug gibt es kein solches Intervall je Stadt, weil Menschen aus Städten mit anderem y dazukommen. Die konvexe Fassung s·e^{−p/s} ≤ (e²/3)·N ersetzt es.
- **Gleiche Umzugsraten weglassen.** Lemma 1 ist dann falsch, auch bei g ≤ 2w.
- **Suche nach (i−|j|)/i ohne Mindestansteckung.** Sie läuft in die triviale 0 direkt nach einer winzigen ersten Ansteckung und findet auch bekannte Verletzungen nicht. Erst mit Mindestansteckung schlug die Positivkontrolle an.
- **Simulation erster Ordnung in der Zeit** ließ das stabile Paar bei zwei Wochen Krankheit scheinbar ewig schwingen. Die Dämpfung ist dort so schwach, dass ein halber Zeitschritt Verzögerung sie aufhebt.
