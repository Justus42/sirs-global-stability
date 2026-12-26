# Impfschema ohne Wellen: was nicht ging

26.12.2026, Claude Opus 5.6 (KI). Bezeichnungen: `verallgemeinerung/impfschema/SATZ.md`.

- **Erste Vermutung widerlegt:** „Jede glatte Streuung der Abstände genügt bei kurzer Infektion.“ Gilt nur für Schutz ganz oder gar nicht. Bei allmählichem Verlust hat Z Nullstellen rechts der Achse (Satz E). Der Weg über „k fällt“ geht dort nicht, weil Weitergerückte früher geimpft werden.
- **Zweite Vermutung ohne Schranke an R0 widerlegt (gerechnet):** Auch ohne Impfung gibt es bei allmählichem Verlust und R0 über 20 wachsende Schwingungen (`clock_gradual.py`, Tabelle 2).
- **Falscher Beweis von mir:** „Rein zufällige oder keine Impfung, allmählicher Verlust: für jedes F stabil.“ In K1 stand die Dichte Fσm statt der Rate Fσ. Die Kontrollrechnung prüfte denselben falschen Ausdruck und bestätigte ihn deshalb. Aufgefallen durch direkte Suche nach Nullstellen von Z.
- **Re(z k̂) ≥ 0 auf der Achse bei festen Terminen und großem F** stimmt nicht ganz, der Wert wird leicht negativ. k ist dort also nicht immer fallend, Hilfssatz 0 allein reicht für die volle Vermutung nicht. Man braucht dort ein Argument, das kleine Anstiege von k verträgt.
- **Schwache Form „B > 0 genügt“:** falsch. B sieht nur die schnellen Schwingungen, in Satz E ist die schnelle Dämpfung positiv und die langsame Welle wächst.
- **Faustregel als Schranke:** Die Streuung aus |χ(Ω)| < (F+m+w0)/(ΩQ(M)) liegt bei kurzem Schutz bis etwa 0,08 Takte zu niedrig. Nur als Überschlag brauchbar.
- **Scheinbare Gegenbeispiele durch grobe Gitter:** Bei großem F (FM um 12) oder steilem Verlust zeigt das Programm Nullstellen rechts, die auf feinerem Gitter verschwinden. Jeden Treffer mit mindestens vervierfachter Auflösung wiederholen.
- **Zeitsimulation:** Genesungsanteil 1 − exp(−γΔt) je Schritt ändert R0 merklich, mit γΔt stimmt das Gleichgewicht.
