# Vermutung von Forien, Pang, Pardoux, Zotsa-Ngoufack: Voraussetzungen und Stand der Literatur

26.12.2026, Claude Opus 5.6 (KI). Eine Runde, kein Lean. Status **behauptet**: Handbeweise, von einer anderen Sitzung desselben KI-Modells gegengelesen (`../../pruefungen/pr-329.md`), von keinem Mathematiker. Beweise in `BEWEIS.md`. „Nicht gefunden“ heißt nicht „neu“.

Gemeint ist Conjecture 4.1 in „Stochastic epidemic models with varying infectivity and waning immunity“, Ann. Appl. Probab. 35(3), 2175–2216, 2025, [doi](https://doi.org/10.1214/25-AAP2170), [arXiv 2210.04667v2](https://arxiv.org/abs/2210.04667v2): Oberhalb der Schwelle läuft jeder Verlauf ins Gleichgewicht mit Infektion.

**Geprüft an der Zeitschriftenfassung** ([frei beim NSF-Archiv](https://par.nsf.gov/biblio/10630622), S. 2175–2216) und an arXiv v1 und v2. 2.1, 4.1 bis 4.4, Theorem 4.2, Conjecture 4.1 und 4.2 lauten in der Zeitschrift inhaltlich genauso wie in v2, auch das deterministische t_δ und das positive h.

## 1. Antwort

1. **Der Hinweis stimmt: Wörtlich genommen ist die Vermutung leer.** 2.1(ii) und 4.3 zusammen sagen, dass nach einer festen Zeit niemand mehr ansteckt. 4.4 sagt, dass die mittlere Ansteckungskraft nie null wird. Beides zugleich geht nur mit R0 = 0. Dasselbe trifft Theorem 4.2(ii), den Satz, dass die Infektion nicht verschwindet. Alle drei Fassungen haben das Problem.
2. **Kleinste Korrektur (K1):** In 4.3 darf die Zeit t_δ, nach der man fast wieder voll empfänglich ist, von Mensch zu Mensch verschieden sein, solange ihr Mittelwert endlich ist. Theorem 4.2(ii) bleibt dann richtig (Satz 2). Das übliche SIRS-Modell ist erlaubt, eine begrenzte Ansteckungsdauer nicht.
3. **Weitere Fassung (K2):** zusätzlich die Bedingung mit h aus 4.4 streichen und dafür verlangen, dass am Anfang nicht alle infiziert sind. Auch dann bleibt die Infektion auf Dauer (Satz 3), und feste Ansteckungsdauern sind erlaubt.
4. **Auch korrigiert ist die Vermutung wohl falsch.** Für Schutz von fester Dauer haben Diekmann und Montijn die genaue Stabilitätsgrenze 1982 bewiesen, das Beispiel mit 1 und 5 fällt darunter. Dass Schutz von fester Dauer das Gleichgewicht instabil machen kann, ist seit 1981/82 bekannt, und solche Modelle erfüllen K1 oder K2. Für Conjecture 4.1 fehlt hier der strenge Nachweis an einem erlaubten Anfang (`BEWEIS.md`, Abschnitt 6). **Nachtrag:** Ihn gibt inzwischen ein Handbeweis für drei andere Beispiele, zwei davon unter K1 (`../forien-gegenbeispiel/`, Status behauptet).
5. **Eine Antwort auf die Vermutung habe ich nicht gefunden**, auch keinen Hinweis auf die leeren Voraussetzungen.

## 2. Welche Fassung meinten die Autoren?

Belegt ist nur der Wortlaut, das Folgende ist gefolgert.

- Remark 4.4 der Arbeit nennt das SIRS-Modell mit beliebigen Verteilungen als Spezialfall. Mit exponentieller Dauer verletzt es 4.3 wörtlich. K1 behebt genau das.
- **Dieselbe Stelle steht 2026 noch einmal:** Zotsa-Ngoufack, [arXiv 2609.04601](https://arxiv.org/abs/2609.04601) (Impfkampagnen), Assumption 2.2, schreibt, weil γ nichtfallend sei, gebe es ein deterministisches t_δ. Das stimmt für zufälliges γ nicht: Bei γ = 1 ab Genesung und exponentieller Dauer gibt es keines. Example 2.1 wendet den Satz dann auf das gewöhnliche SIRS-Modell an. Gemeint war also offenbar eine Fassung wie K1.
- Guérin und Zotsa-Ngoufack schreiben in [2505.00601v2](https://arxiv.org/abs/2505.00601v2) zu ihrer ähnlichen Bedingung A3 selbst, dass eine feste Zeit eine begrenzte Ansteckungsdauer erzwingt und die Exponentialverteilung ausschließt.
- „Positive“ könnte im französischen Sinn ≥ 0 heißen. Dann ist die Vermutung nicht leer, aber schon falsch, wenn am Anfang alle infiziert sind (`BEWEIS.md`, Abschnitt 1).

Remark 4.4 folgt der Satz, für die dort genannten SIS- und SIRS-Modelle sei bekannt, dass alles ins Gleichgewicht läuft. Für exponentielle Dauern von Ansteckung und Schutz stimmt das. Für beliebige Verteilungen passt es nicht zu den Arbeiten von 1981 und 1982.

## 3. Was ist bekannt?

**[V]** Volltext in den hier wichtigen Teilen, **[A]** nur Abstract oder Suchauszug, **[Z]** nur über andere Arbeiten.

**Instabilität und Dauerwellen**

| Arbeit | Inhalt | Bezug |
|---|---|---|
| Hethcote, Stech, van den Driessche 1981, SIAM J. Appl. Math. 40, 1–9, [doi](https://doi.org/10.1137/0140001) [Z] | Exponentielle Ansteckungsdauer, danach fester Schutz: stabile periodische Lösungen (nach [Gonçalves u. a. 2010](https://arxiv.org/abs/0912.1250), [V]) | erfüllt K1 |
| Stech, Williams 1981, J. Math. Biol. 11, 95–103, [doi](https://doi.org/10.1007/BF00275827) [Z] | Bedingung an die Verteilung der Schutzdauer: Gilt sie, ist das Gleichgewicht global stabil, sonst gibt es instabile Fälle (`../immunstufen/SATZ.md`, Abschnitt 7) | Exponentielle Ansteckung, erfüllt K1 |
| Diekmann, Montijn 1982, J. Math. Biol. 14, 117–127, [doi](https://doi.org/10.1007/BF02154757), gelesen als [Preprint TW 215/81](https://ir.cwi.nl/pub/7639/7639D.pdf) [V] | Beliebiges Ansteckungsprofil p, jeder ist genau ζ nach der Infektion wieder empfänglich. **Scharfe Grenze:** Das Gleichgewicht bleibt genau dann für alle R0 > 1 linear stabil, wenn ∫ sin(2πnt/ζ)p(t)dt ≤ 0 für alle n ≥ 1. Sonst kippt es ab einem kritischen R0 und wird nie wieder stabil, und unter milden Annahmen zweigt mindestens eine periodische Lösung ab. Ist der Schutz mindestens so lang wie Latenz und Ansteckung zusammen, kippt es immer | erfüllt K2. **Das Beispiel 1/5 ist genau dieses Modell.** Nach ihren Formeln kippt es bei R0 ≈ 1,525 (`results/instab.txt`), also vor R0 = 2 |
| Nevermann, Gros 2024, [2411.02146](https://arxiv.org/abs/2411.02146) [A] | Wie stark die Schutzdauer streuen darf, bevor die Wellen verschwinden | K1 |
| Scarabel, Coldwell, Cassidy 2025, [2511.09196](https://arxiv.org/abs/2511.09196) [V] | **Ganz ohne feste Dauern:** gammaverteilte Dauer, exponentiell fallende Ansteckungskraft. Numerisch Hopf-Verzweigung, dazu Bereiche, in denen stabiles Gleichgewicht und stabile Welle nebeneinander bestehen | erfüllt K1 (eigene Prüfung) |

Die Kippstelle von Scarabel u. a. (Formparameter 8,31 bei R0 = 2,2, mittlerer Dauer 5, k_d = 4,2) habe ich mit (C) unabhängig nachgerechnet: bei 8 stabil, bei 9 instabil (Gleitkomma, `results/instab.txt`).

**Im eigenen Repo:** Das Beispiel mit drei Immunstufen (`lean/SIRS/ImmuneStages/ThreeStages.lean`, `pr-062`) erfüllt K1. Dass sein Gleichgewicht nicht stabil ist, ist in Lean bewiesen und geprüft. Lean sagt nicht, dass ein Verlauf mit erlaubtem Anfang das Gleichgewicht verfehlt.

**Folgearbeiten zur Vermutung**

| Arbeit | Was sie zum Einpendeln sagt |
|---|---|
| Guérin, Zotsa-Ngoufack, [2505.00601v2](https://arxiv.org/abs/2505.00601v2), 2.11.2026 [V] | Zitiert die Arbeit, erwähnt die Vermutung nicht. Lokale Stabilität ohne Gedächtnis, *falls* eine Gleichung wie (C) keine Nullstelle mit Re ≥ 0 hat. Ausgeführt nur für ein SIS-Beispiel ohne Schutzphase mit gekappter Exponentialdauer. Mit Gedächtnis ausdrücklich offen. Kein instabiler Fall genannt |
| Zotsa-Ngoufack, [2609.04601](https://arxiv.org/abs/2609.04601), 2026 [V] | Schwelle und Überdauern, kein Einpendeln, wiederholt die Annahme (Abschnitt 2) |
| Zotsa-Ngoufack, [2311.02260](https://arxiv.org/abs/2311.02260), [2505.15617](https://arxiv.org/abs/2505.15617); Forien, Pardoux, [2606.11845](https://arxiv.org/abs/2606.11845) [V, Textsuche] | Zentraler Grenzwertsatz und Gesetz der großen Zahlen, nichts zum Einpendeln |
| Foutel-Rodier, Charpentier, Guérin, [2306.13633](https://arxiv.org/abs/2306.13633), J. Math. Biol. 2025 [V] | Verwandtes Modell mit Impfung: Stabilität scheint „out of reach“, in ihren Simulationen lief alles ins Gleichgewicht. Hethcote u. a. 1981 steht im Literaturverzeichnis |

## 4. Folgerung für die neue Vermutung

- K1 und K2 sind der Rahmen, die Bedingung für das Einpendeln muss zusätzlich an Schutzverlauf **und** Ansteckungsverlauf ansetzen. Das Beispiel von Scarabel u. a. hat keine eigene Schutzphase nach der Genesung und schwingt trotzdem.
- Eine Bedingung, die nur lokale Stabilität sichert, reicht nicht, denn dort bestehen Gleichgewicht und Welle nebeneinander (numerisch).
- Je schärfer die Schutzdauer bei allen gleich ist, desto eher kippt es: Bei festem Schutz ist das Gleichgewicht für jedes Ansteckungsprofil mit endlicher mittlerer Generationszeit und jedes R0 > 1 linear instabil, sobald der Schutz lang genug ist (Satz 4). „Linear instabil“ heißt: Die charakteristische Gleichung (C) hat eine Nullstelle mit positivem Realteil.

## 5. Lücken

- Hethcote u. a. 1981 und Stech und Williams 1981 nicht im Original gelesen. Vor jeder Aussage zur Neuheit nötig. Diekmann und Montijn 1982 nur als Preprint gelesen, nicht mit der Druckfassung verglichen.
- Dissertation von Zotsa-Ngoufack (Aix-Marseille 2024) nicht gelesen, nur die [Vortragsfolien](https://bricezotsa.github.io/portfolio/Beamer_These.pdf). Dort steht die Vermutung ohne genaue Voraussetzungen („sous certaines hypothèses“), dazu eine Liste versuchter Methoden zur Stabilität (Doeblin, Entropie, abstrakte Cauchy-Probleme) und kein Gegenbeispiel.
- Semantic Scholar nennt vier zitierende Arbeiten. Zwei davon nicht gelesen: „An Immuno-Epidemiological Model: From Individual-Based Approach to Endemic States“ (2026, [doi](https://doi.org/10.1002/mma.70926)), der Titel klingt einschlägig, und [2410.17200](https://arxiv.org/abs/2410.17200) (SIR, dem Titel nach ohne Schutzverlust). Google Scholar, MathSciNet und zbMATH nicht durchsucht.
- Kein Sicherheitsfilter hat eine Suche gestoppt. Nichts ging nach außen.
