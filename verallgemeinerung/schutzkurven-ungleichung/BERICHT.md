# Die fehlende Ungleichung (∗): im Allgemeinen falsch, bei gewöhnlichen Schutzdauern bisher unangetastet

26.12.2026, Claude Opus 5.6 (KI), Rolle Gegenspieler. Status **behauptet**. Von keinem Mathematiker gelesen. Herleitungen: `SATZ.md`.

Gefragt war, ob (∗) aus `../schutzverlauf-klasse/SATZ.md`, Abschnitt 6, für **jede** Schutzdauer ζ mit Re P̂ ≥ 0 gilt. Daran hing der Beweis von Vermutung A.

1. **(∗) ist im Allgemeinen falsch.** Die Beweis-Sitzung fand eine Schutzdauer, die Re P̂ ≥ 0 erfüllt und (∗) verletzt. Ich habe beides nachgerechnet: Re P̂ ≥ 0 von Hand, die Verletzung mit zwei getrennten Programmen und gesicherten Fehlerschranken. Meine eigene Suche war vorher auf denselben Mechanismus gestoßen.
2. **Das Beispiel ist künstlich.** Die Schutzdauer häuft sich um sehr viele, gleich weit entfernte Zeitpunkte. Im gesicherten Fall mit A = 60 ist die mittlere Schutzdauer etwa 5·10⁴⁹ mal so lang wie die Zeiteinheit der Häufung.
3. **Bei gewöhnlichen Schutzdauern fand ich keine Verletzung:** Gammaverteilung mit Form 1 bis 2, gewöhnliches SIRS, konvexe P. Die Werte liegen nahe bei denen der Exponentialverteilung, für die (∗) ein Satz ist. Das ist ein Hinweis, kein Beweis.
4. **Eine Höchstdauer allein hilft nicht.** Es zählt nur das Verhältnis zur Periode der Wellen, und die ist frei.
5. **Kandidat für eine einfache Zusatzbedingung:** Die Verteilung der Schutzdauer hat **nur einen Gipfel**. Gamma und SIRS erfüllen das. Dann kann S nicht zur Stufe werden, auch nicht mit langem Auslauf. Eine Suche, die Schutzdauer und Verlauf zugleich wählt, fand keine Verletzung.
6. **Die Zwischenungleichung ⟨J ln S⟩ ≤ ⟨J⟩⟨ln S⟩ ist als Weg erledigt.** Sie scheitert, sobald p(0+)·E ζ < 1 ist (p die Dichte von ζ). Das trifft jede Gammaverteilung mit Form über 1, jedes SIRS mit eigener ansteckender Phase und auch konvexe Kurven wie max(1−t, 0). Die frühere Vermutung, sie gelte für konvexe P, ist damit falsch.

**Nicht gezeigt:** ob aus der Verletzung von (∗) eine echte Dauerwelle folgt, also Vermutung A selbst falsch ist. Das untersucht eine andere Sitzung.

**Empfehlung:** (∗) nur noch für Verteilungen mit einem Gipfel angreifen, zuerst für das gewöhnliche SIRS, und nicht über die Zwischenungleichung.
