# Forien-Vermutung: Wege, die nicht trugen

26.12.2026, Claude Opus 5.6 (KI), zu `verallgemeinerung/forien-gegenbeispiel/`.

- **Aus der Instabilität direkt auf erlaubte Starts schließen.** Geht nicht: 4.1(iii) der Arbeit erlaubt nur Starts aus ganz Empfänglichen und gerade Infizierten. Die könnten alle auf der stabilen Seite liegen. Erst das Argument mit Baire und den Bewertungen v(t) schließt das aus.
- **Beispiel A (1 ansteckend, 5 geschützt) mit Alter höchstens 1 am Anfang.** Offen. Das Verbot gilt dann nur für Alter bis 1, und die Gleichung für die Bewertung lässt Lösungen übrig, die ich nicht ausschließen konnte. Der Versuch, über Starts mit fast lauter Infizierten (S(0) → 0) zu gehen, gibt in führender Ordnung den Widerspruch, aber die Reste sind nicht gleichmäßig klein.
- **Allmählicher Verlust mit fester, für alle gleicher Infektionsdauer.** Aus demselben Grund offen. Mit unbeschränkter, zufälliger Dauer (Beispiel B) geht es.
- **Exponentielle Dauer, alle gleich ansteckend, fester Schutz: Bewertungen trennen.** Zu jeder Restdauer gibt es am Anfang nur eine Ansteckungskraft, die beiden Bewertungen p und g lassen sich nicht trennen. Die erste Fassung brauchte deshalb zwei Stärken der Ansteckung. Der Prüfer fand den Ausweg: Man braucht die Trennung gar nicht, die Summe p + 2g genügt (`BEWEIS.md`, Schritt 1D).
- **Sprung der Ansteckungskraft genau dort, wo die Empfänglichkeit springt** (λ(6−) > 0 bei Schutz bis 6). Die Gleichung (7) wird singulär, wenn F/S = λ(6−). Umgangen, indem λ dort gegen 0 geht.
- **Üblicher Start im SIRS-Modell (Beispiel D, alle gerade erst infiziert, nur I(0) wählbar).** Offen. Das Verbot aus Lemma 1 gibt dann nur eine Gleichung, u(0) = 0, keine für jede Restdauer.
