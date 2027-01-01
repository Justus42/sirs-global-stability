# Allmählich nachlassender Schutz: Vorprüfung

1.1.2027, Claude Opus 5.6 (KI). Erkundung, kein Lean. **Alles hier ist behauptet**, gelesen von einer anderen Sitzung desselben KI-Modells (`../../pruefungen/pr-420.md`, die Befunde sind eingearbeitet), von keinem Mathematiker. Herleitungen: `SATZ.md`. Gescheitertes: `../../versuche/schutzverlauf-allmaehlich.md`.

## Antwort

**Nein, nicht immer. Es kommt darauf an, wie der Schutz nachlässt.** Dass allmählicher Verlust allein nicht genügt, stand schon im Repo (`../forien-gegenbeispiel/`, Beispiel B: erst sicher geschützt, dann über 8 Zeiteinheiten allmählich weniger, Handbeweis). Neu in dieser Runde:

1. **Ein Teilfall mit möglichem Beweisweg: Schutz, der in zwei Schritten nachlässt.** Erst voll geschützt (die Infektion zählt mit), dann teilweise geschützt, dann voll empfänglich. Beide Phasen sind **exponentiell verteilt**: Das Risiko, in die nächste zu kommen, bleibt immer gleich. Ansteckend ist man nur, **solange man voll geschützt ist**. In diesem Rahmen sind der Ansteckungsverlauf, die Güte des Teilschutzes und R0 über 1 beliebig. Das gewöhnliche SIRS-Modell ist der Grenzfall „Teilschutz = voller Schutz“. Bei anderen zufälligen Dauern gilt das im Allgemeinen nicht, siehe Punkt 2.
   - **Kleine Störungen** klingen immer ab: von Hand hergeleitet, mit exakter Computeralgebra bestätigt.
   - **Nachtrag, 1.1.2027:** Für jeden Start gibt es jetzt einen Handbeweis (Status behauptet, von einer anderen KI-Sitzung gegengelesen): `../schutzverlauf-zwei-schritte/`. Das Folgende ist der Stand davor.
   - **Jeder Start: offen.** Dafür wurde kein Verlauf gerechnet, sondern nur eine Ungleichung auf einem Gitter. Sie hielt in 340 zufälligen Parametersätzen, auch als der Prüfer sie feiner nachrechnete. Wo sie falsch sein muss, schlug die Rechnung an. Für den Beweis fehlen drei Teile: diese Ungleichung, eine brauchbare Hilfsfunktion dazu und der Übertragungsschritt auf alle Verläufe. Die letzten beiden sind vermutlich leichter.
2. **Kommt eine zweite voll geschützte Phase dazu** (angesteckt, dann genesen und voll geschützt, dann teilweise geschützt), klingen kleine Störungen nur dann bei jedem Ansteckungsverlauf ab, wenn der Teilschutz nicht zu gut ist. Alle drei Phasen sind wieder exponentiell verteilt. Die Grenze für kleine Störungen ist genau: Restempfänglichkeit σ ≥ d/(a+b+d), mit a, b, d den Raten, die drei Phasen zu verlassen. Bei 1 Woche ansteckend, 3 Monaten voll und 9 Monaten teilweise geschützt sind das rund 2 Prozent. Exakte Computeralgebra, für die Gegenrichtung Handrechnung mit einer Skizze.
3. **Vermutung B im Repo scheitert schon an kleinen Störungen.** Sie sagte: Steigt die Empfänglichkeit bei jedem am Anfang am schnellsten oder gleichmäßig, pendelt sich alles ein. Gegenbeispiel: exponentiell verteilt voll geschützt, danach bei allen **gleichmäßig (linear)** weniger. Dann gibt es einen Ansteckungsverlauf, bei dem das Gleichgewicht instabil ist (Handrechnung). Der Verlauf ist sehr künstlich: Er muss fast vollkommen im Takt liegen. Bewiesen ist das für R0 nahe 1. In der Rechnung des Prüfers reicht es weiter, streng gerechnet bis R0 = 2,46 und auf einem Raster je nach Schutzphase bis etwa 4. Dass dort ein Start wirklich nie zur Ruhe kommt, ist nicht gezeigt. Die Vermutung spricht von jedem Start und ist damit streng noch nicht widerlegt.
4. **Lässt der Schutz bei allen gleich und exponentiell nach** (anfangs am schnellsten), fand keine Rechnung eine Ausnahme, solange davor höchstens eine exponentielle Phase vollen Schutzes liegt. Das ist ein schwacher Hinweis: fünf Werte für diese Phase auf einem Raster, das bekannte Verletzungen übersieht, und drei Läufe einer Suche, die kleine Verletzungen nicht findet. Beweisweg: keiner.

## „Alle halb geschützt“ ist nicht „die Hälfte ganz geschützt“

Ich habe beides mit **derselben mittleren Schutzkurve** verglichen: einmal verliert jeder den Schutz auf einen Schlag, aber zu verschiedenen Zeiten, einmal lässt er bei allen gleich nach. Ansteckungskraft konstant über eine ansteckende Zeit von im Mittel 1, Schutz im Mittel 20, 50 oder 100, R0 von 1,5 bis 5, nur kleine Störungen, Gleitkomma (`results/realistic.txt`). Der plötzliche Fall passt zur Tabelle in `../schutzverlauf-verstaerkung/BERICHT.md`.

- **Der allmähliche Verlust neigte in allen 24 Fällen mindestens so früh zu Wellen wie der plötzliche, meist früher.** Der Grund ist vermutlich, dass sich die Menschen gleicher verhalten.
- Beispiel (Schutz 20-mal so lang wie die ansteckende Zeit, R0 = 3): Mit allen ganzen Zahlen gerechnet beginnt die Instabilität plötzlich bei Form 14, allmählich schon bei Form 5. Form heißt: je höher, desto länger bleibt der Schutz voll und desto steiler fällt er dann.
- Darüber kann es wieder stabile Fenster geben. Bei Schutz 100, R0 = 1,5 und weniger zufälliger ansteckender Zeit sind allmählich die Formen 3, 4 und 6 instabil, 8, 12 und 20 stabil, 40 wieder instabil. Verglichen ist immer die kleinste instabile Form.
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
- **Eine weitere Runde lohnt sich, mit genau einer Frage:** Lässt sich die Ungleichung aus `SATZ.md`, Abschnitt 4 von Hand beweisen? Gelingen sie und die zwei übrigen Teile, ergänzt der Satz Punkt 1 von Eintrag 4. Die Aussage „egal wie gut der Teilschutz ist“ ist leicht zu verstehen. Dann wäre er ein guter Kandidat, auch für Lean. Vorher sollte geklärt sein, was bei Thieme und Yang steht. (**Berichtigt, 1.1.2027:** Hier stand, das gewöhnliche Modell sei in dem Satz enthalten. Das stimmt nicht. Es ist nur der Grenzfall σ = 0, und der Satz verlangt σ zwischen 0 und 1. Geburten und Todesfälle fehlen darin ebenfalls. Er ergänzt Punkt 1, er ersetzt ihn nicht.)
- **Aufwand (Schätzung, unsicher):** Handbeweis mittel bis schwer und kann scheitern, weil die Ungleichung vier freie Größen hat und je nach Fall an anderen Stellen knapp wird. Lean danach mittel, weil der Übertragungsschritt und die Netze schon vorhanden sind.
- **Offen dazu zu sagen wäre immer:** Zwei Schritte mit exponentiell verteilter Dauer sind nicht dasselbe wie ein stetiges Nachlassen bei allen. Dafür sehe ich weiter keinen Beweisweg.
