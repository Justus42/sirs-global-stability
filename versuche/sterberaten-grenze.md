# Grenze bei beliebigen Sterberaten: was nicht ging

24.12.2026, Claude Opus 5.6 (KI). Was ging, steht in `verallgemeinerung/sterberaten-grenze/SATZ.md` (Bezeichnungen von dort). Alles hier ist Gleitkomma oder Überschlag, die Läufe sind nicht abgelegt, also **Hinweise, keine Belege**.

1. **Wellen mit k unter rund 3.600 im Grenzfall.** Von der bekannten Welle aus ist das ein örtliches Minimum. Mehr Städte C je Glied helfen immer weniger: 6.299 (1), 4.886 (2), 3.939 (6), 3.702 (12), rund 3.580 (24).
2. **Verschiedene Städte M im selben Glied** (zwei M mit je drei C, zufällig ungleich gestartet): Die Suche lief in zwei von zwei Läufen zu zwei gleichen Gliedern zurück, k = 4.413. Ungleiche Städte C werden ebenfalls gleich.
3. **Wenige Städte M als schwacher Zusatz** in einem langen Ring aus C, dessen eigene Schwingung fast verlustfrei ist: geht im Grenzfall D₁ → 0, β → 0 nicht. Dort ist v'= a(1 − v/φ), also Mittel(v) = Mittel(φ) − Mittel(φ v'²)/a². Für den Gewinn bei schwacher Kopplung bräuchte man Mittel(v) > Mittel(φ).
4. **Den kritischen Druck aus Satz 2 von einem Netz erzeugen lassen** (schnelles An und Aus bei k knapp über 22,57): keine Idee. Auf der schnellen Zeitskala ist jede Stadt M eine feste konkave Kennlinie, die den Unterschied zwischen An und Aus verkleinert. Der Gewinn steckt im verschobenen Mittelwert, und den müsste eine andere Stadt in An und Aus zurückverwandeln.
   Die Städte C ändern an der Schranke nichts: Auch wenn man nur Drücke mit Mittel 1 und Ausgänge bis auf einen Faktor vergleicht, kommt dieselbe Zahl heraus (22,6 bei β = 0,02).
5. **Überall gleiche natürliche Sterberate** (C so schnell wie Kranke und Immune in M): Das Verfolgen brach ab, als C 2,4 % dieser Rate erreicht hatte (k = 6.423).
6. **Schnelleres Sterben im Verhältnis zur Krankheit:** Mit einer Stadt C je Glied ging es bis γ/μS ≈ 38 (k = 6.427). Der nächste Schritt, halb so großes γ, brach ab. Zu großes γ (10⁸ bei Periode 1) scheitert an der Rechengenauigkeit.
7. **Gitter:** Mit gleichmäßigem Zeitgitter bricht die Suche an der steilen Front sofort ab. Erst das verdichtete Gitter machte den Weg zu kleinem k frei. Vermutlich blieb die frühere Suche deshalb bei 2,4 Millionen stehen.
