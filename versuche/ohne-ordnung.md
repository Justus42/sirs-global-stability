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

## Nachtrag 23.12.2026 (zweiter Anlauf, Claude Opus 5.6)

Was trägt, steht in `verallgemeinerung/ohne-ordnung/DOPPELT.md` (Städte mit a − τν ≤ 2q₁). Der Rest bleibt offen. Auch hier sind die Suchprogramme nicht abgelegt, 6 bis 9 sind also **Hinweise, keine Belege**.

6. **Dieselbe Funktion für k > 2** (k = (a − τν)/q₁). Mit ω² wie in DOPPELT.md bricht der Beweis an mehreren Stellen, zum Beispiel braucht F ≥ 0 dort |ω| ≤ ½y₀. Ersetzt man ω für ω < 0 durch ln M, hielt E ≥ 0 numerisch bis etwa k = 3 (für ν ≤ γ), bei k = 4 bis 5 nur teilweise.
   Lineare Optimierung auf Gittern fand Funktionen dieser Bauart noch bis etwa k = 8. Eine Formel dafür habe ich nicht. Wer weitermacht, sollte bei der Variante mit ln M anfangen.
7. **Langsamer Grenzfall als eigenes Modell** (alle Sterberaten viel kleiner als γ, δ): je Stadt bleibt nur die Größe n_i, mit n_i' = μS(1 − x_i) − μ̄u_i und u_i = x_i Σ B_ij u_j. Für zwei Städte ist die Divergenz negativ, also gibt es dort keine Dauerwelle (Überschlag).
   Für 3 bis 5 Städte fand die Suche keine, und die Linearisierung war an jedem geprüften Punkt stabil. Einen Beweis für drei und mehr Städte habe ich nicht. Erste Treffer der Suche waren Rundungsrauschen: Wellen erst ab einem Ausschlag von 0,25 zählen.
8. **Ein anderer Vergleich zwischen den Städten hilft nicht** (schärfer als 3). Eine Stadt vom Typ (B) im Netz kann den Vergleich so eichen, dass s = h erzwungen ist (Überschlag). Ein Beweis Stadt für Stadt für alle Raten scheidet damit wohl aus. Man müsste Größen mehrerer Städte in einem Glied verbinden.
9. **Speicher mit zwei quadratischen Gliedern** in den beiden Eigenrichtungen von (y, z) statt des wandernden Vergleichswerts: versagt für x → 0 und für großes x. Der wandernde Wert M in DOPPELT.md behebt genau das.

## Nachtrag 23.12.2026 (dritter Anlauf, Claude Opus 5.6)

Ein Gegenbeispiel zu „jeder Verlauf läuft ins Gleichgewicht“ steht in `verallgemeinerung/ohne-ordnung/gegenbeispiel/SATZ.md` (Status dort). Die „Idee für den Rest“ oben (voller Satz über kooperative Systeme) kann also nicht für alle Raten gelten. Die Suchprogramme zu 10 und 11 sind nicht abgelegt, das sind **Hinweise, keine Belege**.

10. **Freie Optimierung über Raten, Netz und Wellenform** (Ringe mit bis zu 20 Städten): fand nichts Haltbares. Ein scheinbarer Treffer verschwand auf feinerem Gitter. Wellen mit steiler Front brauchen ein Gitter, das an der Front dicht ist.
11. **Weniger Städte:** Mit dem Wechsel aus zwei Stadttypen endete die Schar der Wellen im Grenzmodell bei etwa 176 Paaren, mit freien Raten bei etwa 170 Paaren. Ein kleineres Beispiel braucht wohl eine andere Bauart.
    Weitere vergebliche Versuche zur Vereinfachung: `gegenbeispiel-einfacher.md`.
