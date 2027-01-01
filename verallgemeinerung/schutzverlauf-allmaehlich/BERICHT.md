# Allmählich nachlassender Schutz: Vorprüfung

1.1.2027, Claude Opus 5.6 (KI). Erkundung, kein Lean. **Alles hier ist behauptet und von niemandem gegengelesen.** Herleitungen: `SATZ.md`. Gescheitertes: `../../versuche/schutzverlauf-allmaehlich.md`.

## Antwort

**Nein, nicht immer. Es kommt darauf an, wie der Schutz nachlässt.** Dass allmählicher Verlust allein nicht genügt, stand schon im Repo (`../forien-gegenbeispiel/`, Beispiel B: erst sicher geschützt, dann über 8 Zeiteinheiten allmählich weniger, Handbeweis). Neu in dieser Runde:

1. **Ein beweisbar wirkender Teilfall: Schutz, der in zwei Schritten nachlässt.** Erst voll geschützt (zufällig lange, die Infektion zählt mit), dann teilweise geschützt (zufällig lange), dann voll empfänglich. Nach der Rechnung pendelt sich das **immer** ein, egal wie gut der Teilschutz ist, wann man ansteckend ist und wie groß R0 über 1 ist. Das gewöhnliche SIRS-Modell ist der Grenzfall „Teilschutz = voller Schutz“.
   - Kleine Störungen klingen immer ab: **Handbeweis**, exakte Algebra.
   - Jeder Start: **nur gerechnet.** Der Beweis hängt an einer Ungleichung in einer Veränderlichen je Kurve. Sie hielt in allen 340 zufälligen Parametersätzen. Wo sie falsch sein muss, schlug dieselbe Rechnung an.
2. **Kommt eine zweite voll geschützte Phase dazu** (angesteckt, dann genesen und voll geschützt, dann teilweise geschützt), gilt das nur, wenn der Teilschutz nicht zu gut ist. Die Grenze für kleine Störungen ist genau: Restempfänglichkeit σ ≥ d/(a+b+d), mit a, b, d den Raten, die drei Phasen zu verlassen. Bei 1 Woche ansteckend, 3 Monaten voll und 9 Monaten teilweise geschützt sind das rund 2 Prozent. **Handbeweis**, für die Gegenrichtung als Skizze.
3. **Vermutung B im Repo scheitert schon an kleinen Störungen.** Sie sagte: Steigt die Empfänglichkeit bei jedem am Anfang am schnellsten oder gleichmäßig, pendelt sich alles ein. Gegenbeispiel: zufällig lange voll geschützt, danach bei allen **gleichmäßig (linear)** weniger. Dann gibt es einen Ansteckungsverlauf, bei dem das Gleichgewicht instabil ist (Handrechnung). Der Verlauf ist sehr künstlich und R0 liegt knapp über 1. Dass dort ein Start wirklich nie zur Ruhe kommt, ist nicht gezeigt.
4. **Lässt der Schutz bei allen gleich und exponentiell nach** (anfangs am schnellsten), fand keine Rechnung eine Ausnahme, solange davor höchstens eine exponentielle Phase vollen Schutzes liegt. Beweisweg: keiner.

## „Alle halb geschützt“ ist nicht „die Hälfte ganz geschützt“

Ich habe beides mit **derselben mittleren Schutzkurve** verglichen: einmal verliert jeder den Schutz auf einen Schlag, aber zu verschiedenen Zeiten, einmal lässt er bei allen gleich nach. Ansteckungskraft konstant über eine ansteckende Zeit von im Mittel 1, Schutz im Mittel 20, 50 oder 100, R0 von 1,5 bis 5, nur kleine Störungen, Gleitkomma (`results/realistic.txt`). Der plötzliche Fall passt zur Tabelle in `../schutzverlauf-verstaerkung/BERICHT.md`.

- **Der allmähliche Verlust neigte in allen 24 Fällen mindestens so früh zu Wellen wie der plötzliche, meist früher.** Der Grund ist vermutlich, dass sich die Menschen gleicher verhalten.
- Beispiel (Schutz 20-mal so lang wie die ansteckende Zeit, R0 = 3): plötzlich instabil ab Form 20, allmählich schon ab Form 6. Form heißt: je höher, desto länger bleibt der Schutz voll und desto steiler fällt er dann.
- Bei Kurven, die sofort oder fast sofort zu fallen beginnen (Form 1 und 2), war das Gleichgewicht in allen 24 Fällen stabil.

Für Ärzte hieße das: Ein Verlauf, der lange voll schützt und dann bei allen etwa gleichzeitig nachlässt, kann Wellen erhalten. Ein Verlauf, der bald nach der Genesung zu sinken beginnt, tut das in den Rechnungen nicht. Für eine echte Krankheit folgt daraus nichts.

## Was bekannt ist

- **Thieme und Yang 2002** ([DOI](https://doi.org/10.1016/s0025-5564(02)00102-5), nur Abstract, über PubMed) behandeln genau das Modell mit konstanter Ansteckungskraft. Sie geben Bedingungen für lokale **und globale** Stabilität an und sagen, dass eine Stufenfunktion instabil sein kann. Ob unser Teilfall bei konstanter Ansteckungskraft darin steckt, **weiß ich nicht**. Das ist die wichtigste Lücke.
- **El Khalifi und Britton 2022** ([arXiv 2211.09062](https://arxiv.org/abs/2211.09062), gelesen) rechnen mit linearem und exponentiellem Nachlassen. Sie zeigen Eindeutigkeit des Gleichgewichts bei zwei Schritten, mehr Schritte sind dort Vermutung. Für die Stabilität verweisen sie auf Thieme und Yang: lokal stabil. Das widerspricht Punkt 3 nicht, dort ist die Ansteckungskraft konstant, bei uns beliebig.
- **Li und Guo 2017** (EJDE 2017, Nr. 121, nur Suchauszug): SIRC-Modell mit teilweise geschützter Gruppe. Einpendeln nur unter Bedingungen an die Parameter, sonst nannten sie es offen.
- **Magal und Ruan 2010** (Proc. R. Soc. A, nur Suchauszug): Dauerschwingungen in einem Influenza-Modell dieser Art, mit Hopf-Verzweigung.
- Einen Satz für beliebige Ansteckungsverläufe bei allmählichem Verlust fand ich nicht. Gesucht wurde kurz. Neuheit ist nicht belegt.

**Lücken:** Die Volltexte von Li und Guo sowie Magal und Ruan waren aus dieser Umgebung nicht erreichbar, ein anderer Weg dorthin wurde gesperrt und nicht weiter versucht. Thieme und Yang ist nicht frei. Der Inhaltsfilter für Suchen griff nicht.

## Empfehlung

- **Jetzt nicht in Eintrag 4.** Dort bleibt der Satz stehen, dass allmählicher Verlust fehlt.
- **Eine weitere Runde lohnt sich, mit genau einer Frage:** Lässt sich die Ungleichung aus `SATZ.md`, Abschnitt 4 von Hand beweisen? Gelingt das, erweitert der Satz Punkt 1 von Eintrag 4: Das gewöhnliche Modell ist darin enthalten, und die Aussage „egal wie gut der Teilschutz ist“ ist leicht zu verstehen. Dann wäre er ein guter Kandidat, auch für Lean.
- **Aufwand (Schätzung, unsicher):** Handbeweis mittel bis schwer und kann scheitern, weil die Ungleichung vier freie Größen hat und je nach Fall an anderen Stellen knapp wird. Lean danach mittel, weil der Übertragungsschritt und die Netze schon vorhanden sind.
- **Offen dazu zu sagen wäre immer:** Zwei Schritte mit zufälliger Dauer sind nicht dasselbe wie ein stetiges Nachlassen bei allen. Dafür sehe ich weiter keinen Beweisweg.
