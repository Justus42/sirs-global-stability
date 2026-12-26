# Altersstruktur mit gemessenen Kontakten: was nicht ging

25.12.2026, Claude Opus 5.6 (KI). Ergebnis: `verallgemeinerung/altersstruktur-kontakte/BERICHT.md`.

- **Nur würfeln.** 400 Zufallsfälle mit Auffrischung ergaben keinen instabilen, kamen aber bis −0,0014 heran. Erst die gezielte Suche fand den schmalen instabilen Bereich. Ein „0 von 400“ allein ist also schwach.
- **Simulation vom gerechneten Gleichgewicht aus, ohne Ausgleich.** Der Zeitschritt verschiebt das Gleichgewicht um rund 1 %. Diese Verschiebung wirkt wie eine große Störung, die Welle ist sofort nicht mehr klein, und die gemessene Wachstumsrate ist wertlos (−0,07 statt +0,06 bei M10). Abhilfe: die Kontaktmatrix zeilenweise um den winzigen Betrag anpassen, dann erst stören.
- **Eigenwerte links der Null ohne Vorsicht.** Die Gesamtzahl bleibt erhalten, das ergibt eine Nullschwingung, deren Rundungsfehler sich über 85 Jahre aufschaukeln. Sie muss exakt entfernt werden. Weit links der Null ist die Determinante trotzdem unbrauchbar, dort gibt es nur Schranken.
- **Zählen der Eigenwerte mit festem Weg bis 2000.** Bei Infektionen unter 4 Tagen zu kurz, die Zählung galt dann als unsauber (62 Fälle). Der Weg verlängert sich jetzt von selbst.
- **Fixpunktsuche für das Gleichgewicht bei RSV mit Teilschutz.** Nahe der Schwelle, ab der Zweitinfektionen allein tragen, läuft sie zu langsam und täuschte einmal eine Instabilität vor. Abhilfe: Newton-Verfahren im Logarithmus und nur Fälle werten, in denen das Gleichgewicht wirklich erreicht ist.
- **Örtliche Suche nach dem kleinsten Altersunterschied (`distance.py`).** Sie blieb bei F = 2 stecken und fand nur Fälle bei R0 unter 1,3. Ein von Hand gewählter schlichter Verlauf (unter 2 Jahren empfänglicher, 2 bis 3 Jahre ansteckender) ist dort bei R0 2 bis 3,5 instabil. Eine örtliche Suche belegt keine Untergrenze, einfache Verläufe gehören als Startpunkte dazu.
