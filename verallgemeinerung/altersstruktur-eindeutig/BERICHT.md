# Altersstruktur: Wann ist das Gleichgewicht eindeutig?

25.12.2026, Claude Opus 5.6 (KI), Auftrag 2 zum Thema Altersstruktur. Status: **behauptet**. Handbeweis, kein Mathematiker hat ihn gelesen. Der Hauptteil (Satz A) steht inzwischen in Lean (`../altersstruktur-eindeutig-lean/BEWEIS.md`, `../altersstruktur-einpendeln-lean/BEWEIS.md`). Eine andere KI-Sitzung hat den Stand `a2fba4c` geprüft und keinen Fehler im Beweis gefunden (`pruefungen/pr-261.md`, eigener Pull Request), ihre Befunde sind eingearbeitet. Beweis: `BEWEIS.md`.

**Antwort.** Die Immunität dauere im Mittel höchstens doppelt so lange wie die Infektion (in Formeln **g ≤ 2w** in jedem Alter). Kann sich die Infektion ausbreiten (R0 > 1), dann gibt es genau ein Gleichgewicht mit Infektion, und jeder Verlauf, bei dem die Infektion nicht ausstirbt, pendelt sich dort ein. Aussterben kann sie bei R0 > 1 nur in Sonderfällen, etwa wenn anfangs nur Menschen infiziert sind, die niemanden mehr anstecken. Empfänglichkeit, Ansteckungskraft und natürliche Sterblichkeit dürfen beliebig vom Alter abhängen.

**Was vorausgesetzt ist.** Trennbare Kontakte (wer wen ansteckt, hängt nur von der Empfänglichkeit des einen und der Ansteckungskraft des anderen ab), ein endliches Höchstalter, eine gleichbleibende Bevölkerung, Neugeborene sind empfänglich, die Krankheit tötet nicht.

**Die 2 ist die genaue Grenze.** Sind g und w in jedem Alter gleich und ist g auch nur etwas größer als 2w, gibt es bei passend langer Lebensspanne Altersverläufe von Empfänglichkeit und Ansteckungskraft mit mindestens drei Gleichgewichten. Je näher g an 2w liegt, desto länger ist die Lebensspanne in unserem Beweis. Ob die Grenze bei fester Lebensspanne höher liegt, ist offen. Konstante Raten allein genügen also nicht.

**Zweite Bedingung, für lange Immunität.** Steigt die Empfänglichkeit mit dem Alter oder bleibt sie gleich, und ist w konstant, dann ist das Gleichgewicht ebenfalls eindeutig. Die Genesungsrate darf dabei beliebig vom Alter abhängen. Ob sich dann alles einpendelt, ist offen. (Allgemeiner genügt, dass b/w mit dem Alter nicht fällt.) Bei lebenslanger Immunität (w = 0) ist das Gleichgewicht immer eindeutig.

## Was das praktisch heißt

- Die erste Bedingung passt zu Infektionen, die lange dauern und kurz schützen. Für Atemwegsinfekte passt sie nicht, dort hält der Schutz viel länger als die Infektion.
- Außerhalb der Bedingung sind mehrere Gleichgewichte möglich, aber nicht zwingend. In unseren drei Beispielen steigt die entscheidende Kurve nur um 0,001 bis 1,3 Prozent, bei extrem gewählten Altersverläufen. Wie mild es geht, klärt Auftrag 3.

## Bezug zu den beiden Arbeiten

- **Okuwa, Inaba, Kuniya 2019** (Einleitung, Modell, Abschnitt zu den Gleichgewichten und Diskussion gelesen, doi 10.3934/mbe.2019304): Sie schreiben, die Eindeutigkeit sei selbst bei trennbaren Kontakten nicht bekannt. Genau dieses Modell behandeln wir: ja bei g ≤ 2w oder nicht fallendem b/w, im Allgemeinen nein.
- **Djaoue u. a., arXiv 2603.15201** (Einleitung und Abschnitt 3.5 gelesen): Mit Mücken gilt unser Satz auch, aber nur ohne Tod durch die Krankheit, mit konstanter Mückenzahl und endlichem Höchstalter. Ihr Modell erlaubt eine Todesrate, die vom Alter abhängt. Damit ist unsere Bedingung nicht mehr ausreichend, dafür gibt es ein Beispiel mit strengen Fehlerschranken (Beispiel D). Es ist ohne Mücken gerechnet, lässt sich aber auf das Mückenmodell übertragen (`BEWEIS.md`, Abschnitt 7).

**Neuheit offen.** Zwei kurze Suchen fanden keinen solchen Satz. Die gründliche Suche ist Auftrag 4.

## Warum es stimmt

Ändert man die Ansteckungskraft in jedem Alter um höchstens ein Prozent, ändert sich unter der Bedingung auch die Zahl der Infizierten in jedem Alter nur um weniger als etwa ein Prozent. Abweichungen vom Gleichgewicht schrumpfen dadurch von einer Lebensspanne zur nächsten, statt sich aufzuschaukeln. Der Kern ist eine Ungleichung von etwa einer Seite.

## Empfehlung

Falls Lean gewünscht ist: zuerst Lemma 1 und die Eindeutigkeit. Beides sind gewöhnliche Differentialgleichungen für eine Kohorte. Das Einpendeln braucht zusätzlich die Theorie des Altersmodells.
