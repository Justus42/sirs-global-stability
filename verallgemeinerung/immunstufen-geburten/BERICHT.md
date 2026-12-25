# Zwei Immunstufen mit Geburten: Pendelt es sich ein?

25.12.2026, Claude Opus 5.6 (KI). Status: der Satz ist **in Lean bewiesen und geprüft** (`../immunstufen-geburten-lean/BEWEIS.md`, `pruefungen/pr-248.md`), die Aussagen über drei Stufen sind weiter **behauptet**, nur von Hand. Kein Mathematiker hat das gelesen. Eine andere KI-Sitzung hat den Stand `3bf61b9` geprüft und keine Lücke gefunden (`pruefungen/pr-236.md`, eigener Pull Request), ihre Befunde zum Text sind eingearbeitet. Herleitung: `SATZ.md`.

**Frage.** Die Immunität geht in zwei Stufen nacheinander verloren. Ohne Geburten ist bewiesen, dass sich die Infektion in jedem Städtenetz einpendelt. Gilt das auch, wenn Menschen geboren werden und sterben?

**Antwort: Ja, ohne zusätzliche Bedingung**, für eine Stadt und für jedes Netz, in dem die Infektion von jeder Stadt in jede andere gelangen kann, auch auf Umwegen. (Führt eine Verbindung nur in eine Richtung, kann eine Stadt dauerhaft frei bleiben.)

- Bei R0 über 1 läuft jeder Verlauf, der mit Infektion startet, in dasselbe feste Gleichgewicht. Bei R0 bis 1 stirbt die Infektion aus.
- Genesung, Dauer beider Immunstufen und Geburtenrate dürfen in jeder Stadt anders sein. Städte mit und ohne Geburten dürfen gemischt vorkommen.
- Auch erlaubt: Die zweite Stufe hält lebenslang.

**Was vorausgesetzt ist.** Geburten- und Sterberate sind in einer Stadt gleich, und alle sterben gleich schnell, egal ob gesund, krank oder immun. Neugeborene sind nicht immun. **Nicht enthalten** sind Tod durch die Krankheit, Impfung, Latenzzeit und Umzug.

## Warum es stimmt

Das Modell mit Geburten ist eine Mischung aus zwei bekannten Fällen mit demselben Gleichgewicht: zwei Immunstufen ohne Geburten, und Immunität bis zum Lebensende mit Geburten. Für beide gibt es eine Größe, die im Lauf der Zeit nie steigt. Mischt man die beiden Größen im richtigen Verhältnis, fällt auch die Mischung. Das Verhältnis ist der Anteil der Genesenen, die sterben, bevor ihre Immunität endet.

Der schwere Teil ist damit der alte Satz ohne Geburten, und der ist in Lean bewiesen. Neu dazu kommt nur etwa eine halbe Seite Rechnung.

## Gegenprobe

- **Gegenbeispiele gesucht, keines gefunden:** in 2.000 Zufallsnetzen stieg die Größe nie, 120 simulierte Netze liefen alle ins Gleichgewicht, 96 gezielte Suchen fanden kein instabiles. Dieselbe Suche findet bei drei Stufen instabile Fälle. Das sind Hinweise, keine Belege.
- **Einfach die alte Formel übernehmen geht nicht:** Mit Geburten versagt sie manchmal. Sie muss angepasst werden.

## Nebenergebnis: drei Stufen

Mit drei Stufen bleibt es falsch, auch mit Geburten: Ein Beispiel mit einer Stadt ist instabil (exakt gerechnet, nur ein Programm). Geburten dämpfen aber. Bei drei gleich langen Stufen und einer Lebenserwartung von 80 Jahren kann eine einzelne Stadt nur schwingen, wenn die drei Stufen zusammen im Mittel kürzer als etwa 11,7 Jahre dauern (Handbeweis). Das Kriterium dahinter ist bekannt, die Zahl haben wir selbst ausgerechnet.

## Neuheit

- **Eine Stadt: nicht neu.** Thieme und van den Driessche haben das 1999 bewiesen, sogar mit Tod durch die Krankheit.
- **Netze:** In einer kurzen Suche fanden wir nichts. Belegt ist die Neuheit nicht. Eine Arbeit von van den Driessche von 1983 mit passendem Titel konnten wir nicht lesen, sie betrifft dem Titel nach nur eine Stadt.

## Empfehlung

1. **Lean: ja.** (Erledigt am 25.12.2026, siehe oben.) Der schwere Teil liegt schon vor (`city_pos`), der Aufwand ist deshalb klein. Der Satz ohne Geburten wäre dann ein Sonderfall, und die Lücke „ohne Geburten“ beim zweiten Kernergebnis in `STATUS.md` wäre geschlossen.
2. **Nicht weiter ausbauen.** Der praktische Nutzen ist begrenzt: Geburten ändern an der Antwort nichts. Tod durch die Krankheit wäre ein eigenes Thema, dort ist schon mit einer Immunstufe nicht alles richtig.
