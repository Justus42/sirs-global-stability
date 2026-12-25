# Altersstruktur: Wann ist das Gleichgewicht eindeutig?

25.12.2026, Claude Opus 5.6 (KI), Auftrag 2 zum Thema Altersstruktur. Status: **behauptet**. Handbeweis, von niemandem gegengelesen, kein Lean, kein Mathematiker. Beweis: `BEWEIS.md`.

**Antwort.** Dauert die Immunität im Mittel höchstens doppelt so lange wie die Infektion (in Formeln **g ≤ 2w** in jedem Alter), dann gibt es genau ein Gleichgewicht mit Infektion, und jeder Verlauf mit Infektion pendelt sich dort ein. Empfänglichkeit, Ansteckungskraft und Sterblichkeit dürfen dabei beliebig vom Alter abhängen.

**Die 2 ist die genaue Grenze.** Sind g und w in jedem Alter gleich und ist g auch nur etwas größer als 2w, gibt es Altersverläufe von Empfänglichkeit und Ansteckungskraft mit mindestens drei Gleichgewichten. Konstante Raten allein genügen also nicht.

**Zweite Bedingung, für lange Immunität.** Steigt die Empfänglichkeit mit dem Alter oder bleibt sie gleich, und ist w konstant, dann ist das Gleichgewicht ebenfalls eindeutig. Die Genesungsrate darf dabei beliebig vom Alter abhängen. Ob sich dann alles einpendelt, ist offen. (Allgemeiner genügt, dass b/w mit dem Alter nicht fällt.)

## Was das praktisch heißt

- Die erste Bedingung passt zu Infektionen, die lange dauern und kurz schützen. Für Atemwegsinfekte passt sie nicht, dort hält der Schutz viel länger als die Infektion.
- Außerhalb der Bedingung sind mehrere Gleichgewichte möglich, aber nicht zwingend. In unseren drei Beispielen steigt die entscheidende Kurve nur um 0,001 bis 1,3 Prozent, bei extrem gewählten Altersverläufen. Wie mild es geht, klärt Auftrag 3.

## Bezug zu den beiden Arbeiten

- **Okuwa, Inaba, Kuniya 2019** (Einleitung, Modell, Abschnitt zu den Gleichgewichten und Diskussion gelesen, doi 10.3934/mbe.2019304): Sie schreiben, die Eindeutigkeit sei selbst bei trennbaren Kontakten nicht bekannt. Genau dieses Modell behandeln wir: ja bei g ≤ 2w oder nicht fallendem b/w, im Allgemeinen nein.
- **Djaoue u. a., arXiv 2603.15201** (Einleitung und Abschnitt 3.5 gelesen): Mit Mücken gilt unser Satz auch, aber nur ohne Tod durch die Krankheit, mit konstanter Mückenzahl und endlichem Höchstalter. Ihr Modell erlaubt eine Todesrate, die vom Alter abhängt. Damit ist unsere Bedingung nicht mehr ausreichend, dafür gibt es ein exakt gerechnetes Beispiel.

**Neuheit offen.** Zwei kurze Suchen fanden keinen solchen Satz. Die gründliche Suche ist Auftrag 4.

## Warum es stimmt

Ändert man die Ansteckungskraft in jedem Alter um höchstens ein Prozent, ändert sich unter der Bedingung auch die Zahl der Infizierten in jedem Alter um weniger als ein Prozent. Abweichungen vom Gleichgewicht schrumpfen dadurch von einer Lebensspanne zur nächsten, statt sich aufzuschaukeln. Der Kern ist eine Ungleichung von etwa einer Seite.

## Empfehlung

1. Beweis gegenlesen lassen, vor allem Lemma 1.
2. Falls Lean gewünscht ist: zuerst Lemma 1 und die Eindeutigkeit. Beides sind gewöhnliche Differentialgleichungen für eine Kohorte. Das Einpendeln braucht zusätzlich die Theorie des Altersmodells.
