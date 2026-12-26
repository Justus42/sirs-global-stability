# Gegenbeispiele zur Vermutung von Forien, Pang, Pardoux und Zotsa-Ngoufack

26.12.2026, Claude Opus 5.6 (KI), Auftrag von Justus. Eine Runde, kein Lean. Status **behauptet**. Eine andere Sitzung hat die erste Fassung gegengelesen und keinen Fehler gefunden (`../../pruefungen/pr-333.md`). Beispiel D ohne Unterschiede zwischen den Menschen kam danach dazu, das hat eine dritte Sitzung gelesen, ebenfalls ohne Fehler (`../../pruefungen/pr-333-schritt-1d.md`). Beweise: `BEWEIS.md`. Sackgassen: `../../versuche/forien-gegenbeispiel.md`.

## Ergebnis

**Die Vermutung ist auch mit korrigierten Voraussetzungen falsch.** Sie sagt: Liegt R0 über der Schwelle, pendelt sich jeder Verlauf auf einen festen Wert ein. Wörtlich sind ihre Voraussetzungen widersprüchlich (`../forien-voraussetzungen/`, Pull Request 329). Für beide dort vorgeschlagenen Korrekturen gibt es Beispiele, in denen erlaubte Starts nicht einpendeln.

![Drei Beispiele](results/wellen.png)

*Simulation. Die Beispiele A, D und B aus der Tabelle, je zwei erlaubte Starts, R0 = 2.*

| Beispiel, R0 = 2 | Voraussetzungen | Gleichgewicht instabil | Erlaubter Start pendelt sich nicht ein |
|---|---|---|---|
| **A**, deines: 1 ansteckend, 5 geschützt, dann voll empfänglich | nur die weite Korrektur K2 | ja, streng gerechnet (0,0668 ± 0,7030i) | **offen**, nur simuliert. Bewiesen, wenn am Anfang auch schon Genesene da sein dürfen |
| **C**, fast wie A: dazu bis zur Zeit 6 eine kleine Restansteckung | K2 | ja, streng gerechnet | ja, Handbeweis |
| **D**, das übliche SIRS-Modell: Ansteckungsdauer zufällig, im Mittel 1, dann Schutz genau 10 | **K1**, die kleinste Korrektur | ja, streng gerechnet (0,0189 ± 0,3865i) | ja, Handbeweis |
| **B**, glatt: Bei jedem Menschen lässt der Schutz allmählich nach, über 8 Zeiteinheiten | **K1** | ja, streng gerechnet (0,0275 ± 0,3007i) | ja, Handbeweis |

- **Deine Rechnung stimmt.** Für A ist zusätzlich streng gerechnet: Es gibt eine echte Dauerwelle mit Periode 10,6727. Die Ansteckungsgefahr schwankt darin etwa zwischen 0,002 und 0,60, im Gleichgewicht wäre sie 0,167.
- **Die zweite Fassung der Vermutung** (Conjecture 4.2, es gibt nur einen Dauerzustand) ist in allen vier Beispielen falsch.
- **„Instabil“ allein hätte nicht gereicht.** Die Arbeit erlaubt am Anfang nur ganz Empfängliche und gerade Infizierte. Man muss ausschließen, dass gerade diese Starts alle einpendeln. Das ist der neue Teil des Beweises. Er zeigt sogar, dass die einpendelnden Starts in der untersuchten Startmenge nur eine „magere“ Menge bilden. Das ist ein Begriff der Topologie, keine Wahrscheinlichkeit. Einen einzelnen Start nennt der Beweis nicht.
- **Grenze bei D: Der übliche Start des SIRS-Modells ist nicht erfasst.** Der Beweis braucht Starts, bei denen frei verteilt sein darf, wie lange die anfangs Infizierten noch ansteckend sind. Die Arbeit erlaubt das. Üblich ist aber, dass alle anfangs Infizierten gerade erst infiziert sind und man nur ihre Zahl wählt. Für diese Starts ist das Schwingen nur simuliert.

## Wo liegt die Grenze? (nur gerechnet, kein Beweis)

Ansteckung im Mittel 1 Zeiteinheit, T = mittlere Schutzdauer.

- **Die Form des Verlusts entscheidet mit, nicht nur, ob er allmählich ist.** Beginnt der Verlust sofort nach der Genesung und verläuft er anfangs am schnellsten oder gleichmäßig, war das Gleichgewicht in allen 24 gerechneten Fällen stabil (T = 5, 20, 50, R0 von 1,5 bis 5, `results/shapes.txt`). Beginnt er langsam und wird schneller, waren 3 von 12 Fällen instabil.
- **Bei langem Schutz reicht auch ein sehr langsamer Verlust nicht:** Bei T = 20 und R0 = 2 ist das Gleichgewicht selbst dann instabil, wenn der Schutz bei jedem über die ganze Spanne von 0 bis 40 s-förmig schwindet.
- **Unterschiede zwischen Menschen dämpfen:** Verliert jeder den Schutz schlagartig, aber zu verschiedenen Zeiten, genügt bei T = 10 und R0 = 2 eine Streuung von etwa 23 %, bei T = 20 etwa 37 % (`results/boundary.txt`).

Das passt als Richtung zum positiven Satz (anderer Auftrag): Kandidat ist „Die Empfänglichkeit steigt nach der Genesung sofort und immer langsamer“.

## Wie sicher ist das?

| Stufe | Was |
|---|---|
| **Bewiesen im Sinn des Projekts** | Noch nichts. |
| **Streng gerechnet, zwei unabhängige Programme** | Instabilität in A bis D, Dauerwelle in A. |
| **Behauptet, Handbeweis** | Nicht alle erlaubten Starts pendeln sich ein (B, C, D). Alle drei gegengelesen. Der entscheidende Schritt für D stammt vom ersten Prüfer und ist deshalb von einer dritten Sitzung gelesen. |
| **Nur simuliert** | Dass die Verläufe auf eine Dauerwelle zulaufen. Auch dass erlaubte Starts in A und der übliche Start in D nicht einpendeln. |

**Bekannt, nicht neu:** Wellen bei fester Schutzdauer kennt man seit 1981 (Hethcote, Stech und van den Driessche). Laut Nachbarauftrag folgt die Instabilität deines Beispiels schon aus einem Satz von Diekmann und Montijn 1982. Darüber hinaus gehen hier der Bezug zur Vermutung, der Nachweis für erlaubte Starts und das glatte Beispiel. Ob das jemand schon hat, ist nicht geklärt.

## Was offen ist

Erlaubte Starts genau in deinem Beispiel A, der übliche Start in D, und ob es das alles schon in der Literatur gibt.
