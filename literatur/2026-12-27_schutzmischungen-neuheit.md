# Literatur: Einpendeln bei gemischten Schutzdauern und Krankheitstoten

Stand 27.12.2026, Claude Opus 5.6 (KI), Literaturwache. Auftrag des Koordinators. Kein Prüfurteil. Verglichen mit
`verallgemeinerung/schutzverlauf-mischungen/SATZ.md` aus PR 396 (Stand `55f1e5a`, dort Status **behauptet**), mit
Satz 1, Satz 2 und Folgerung 3.

Lesestand: **[V]** einschlägige Teile im Volltext gelesen, **[V früher]** in einem älteren Bericht dieses Repos
gelesen und diesmal nicht erneut geöffnet, **[A]** nur Kurzfassung, **[S]** nur Suchauszug, **[T]** nur Titel,
**[E]** eigene Überlegung dieser Sitzung, von niemandem geprüft.

## 1. Ergebnis

| Fall | Was bekannt ist | In den gelesenen Arbeiten nicht gefunden |
|---|---|---|
| **Konstante Raten**, eine Bevölkerung: mehrere Klassen Genesener nebeneinander, Krankheitstote | **Folgt aus Bekanntem, für jedes R0 > 1 und ohne (Λ)**: aus dem Kriterium von Thieme, van den Driessche 1999 (Theorem 3.1), mit eigener kurzer Rechnung [E], siehe Abschnitt 2 | |
| **Beliebiger Ansteckungsverlauf, alle lebenslang geschützt oder tot**, mit Geburten | bekannt für jedes R0 > 1 (Meehan u. a. und andere, Abschnitt 3) | |
| **Beliebiger Ansteckungsverlauf, eine exponentielle Schutzdauer, dazu Krankheitstote** | Teile bekannt, unter Bedingungen an Raten und Verlauf (Enatsu, Nakata, Muroya 2012) | der Fall ohne solche Bedingungen |
| **Beliebiger Ansteckungsverlauf, mehrere Schutzdauern nebeneinander** (Satz 1, Folgerung 3) | nur einzelne Paare aus Schutz und Ansteckungsverlauf (Gripenberg 1981) | die Aussage von Satz 1, auch für R0 bis 2 |
| **Ungleichung (∗) für Mischungen** (Satz 2) | | die Ungleichung. Die Suche dazu war dünn |

„Nicht gefunden“ heißt nicht „neu“. Wichtige Arbeiten sind ungelesen (Abschnitt 6).

**Folge für die Texte:** Was über das Bekannte hinausgehen könnte, ist der **beliebige Verlauf der Ansteckungskraft**,
nicht die Mischung der Schutzdauern an sich und nicht die Krankheitstoten an sich. Bei konstanten Raten ist Satz 1
sogar schwächer als das Bekannte, weil er R0 ≤ 2 und (Λ) verlangt.

## 2. Konstante Raten

**Thieme, van den Driessche 1999**, „Global stability in cyclic epidemic models with disease fatalities“, Fields Inst.
Commun. 21, 459–472, [10.1090/fic/021/38](https://doi.org/10.1090/fic/021/38) **[V früher]**, Angaben nach
`2026-12-23_volltexte-huang-thieme.md` und `2026-12-22_kernergebnisse.md`:

- Eine Bevölkerung, Ansteckung nach Anzahl, natürliche Sterberate μ > 0, zusätzliche Krankheitstote, exponentielle
  ansteckende Zeit mit gleich bleibender Ansteckungsfähigkeit, **Schutzdauer beliebig verteilt**.
- Theorem 3.1: global stabil bei R0 > 1, wenn eine Ungleichung für den Realteil einer Laplace-Transformierten gilt.
- Theorem 5.1: eine Stufe, dann mehrere parallele, global stabil ohne Zusatzbedingung. Das ist **nicht genau unser
  Fall**, denn in Satz 1 liegen die Gruppen direkt nach der Ansteckung nebeneinander. Theorem 6.1 enthält einen
  Übergang in bleibende Immunität. Wir stützen uns deshalb nur auf Theorem 3.1.

**Warum Theorem 3.1 alle unsere Mischungen erfasst [E].** Ihr Kriterium lautet in der Wiedergabe unseres Repos
1 + c·Re ∫Q(a)e^{−iωa}da > 0, mit Q(a) dem Anteil, der a Zeiteinheiten nach dem Ende der Ansteckung noch fehlt. Für eine Mischung
Q(a) = Σ w_k e^{−(γ_k+μ)a} ist der Realteil Σ w_k (γ_k+μ)/((γ_k+μ)² + ω²) ≥ 0. Das Kriterium gilt also immer, für jede Zahl von
Gruppen, jedes R0 > 1 und beliebig seltene, lang geschützte Gruppen. Lebenslang Geschützte und Krankheitstote gehen mit
γ_k = 0 ein, also mit Rate μ, wie in Folgerung 3. Ohne Geburten (μ = 0) steht dasselbe Kriterium bei Stech und Williams 1981,
[10.1007/BF00275827](https://doi.org/10.1007/BF00275827), im Repo nur über andere Arbeiten bekannt. Im Repo selbst ist
der Fall λ̄ = βe^{−ct} Satz 5 in `verallgemeinerung/schutzverlauf-klasse/SATZ.md`.

**Weitere Arbeiten mit konstanten Raten**

| Quelle | Inhalt | Verhältnis | Stand |
|---|---|---|---|
| Cervantes-Pérez, Ávila-Vales 2017, [arXiv 1707.06601](https://arxiv.org/abs/1707.06601) | Übergang I → S neben I → R → S, Krankheitstote, allgemeine Ansteckung. Global stabil unter den Annahmen (A1), (A2). Bei Ansteckung βSI ist (A2) mit k1 = (2μ+α)/β immer erfüllt [E], es bleibt (A1): (2μ+α)(μ+δ) > μγ2 | Mischung aus „kein Schutz“, einer Schutzdauer und Tod | [V] |
| Li u. a. 2017, Appl. Math. Lett. 70, 52–57 | Vorläufer dazu mit Ansteckung S·f(I) | ebenso, Bedingungen unbekannt | nur über die vorige Arbeit |
| Adda, Bichara 2011, [arXiv 1112.2662](https://arxiv.org/abs/1112.2662) | SIR und SIRS mit verschiedenen Sterberaten, global ohne Bedingung. Die Geburten gleichen dort alle Todesfälle aus | eine Schutzklasse; Tote werden sofort ersetzt, anders als in Folgerung 3 | [V] |
| **El Khalifi, Britton 2023**, [arXiv 2311.00592](https://arxiv.org/abs/2311.00592) | **zwei Gruppen mit verschiedener Rate des Schutzverlusts**, Geburten und Todesfälle. Für das Modell mit Verlust auf einen Schlag: genau ein endemisches Gleichgewicht bei R0 > 1 (Proposition 1) | **keine Stabilitätsaussage** für dieses Gleichgewicht. Anderes Modell, siehe unten | [V] |
| Avram, Adenane, Halanay 2022, [arXiv 2205.03700](https://arxiv.org/abs/2205.03700) | viele Infektionsstadien, eine Klasse Genesener, Schutzverlust, Krankheitstote, Ansteckung nach Anteil | nennt schon die lokale Stabilität allgemein offen. Anderes Ansteckungsgesetz | [V] |

**Wichtiger Unterschied zu El Khalifi und Britton.** Dort gehört ein Mensch **dauerhaft** zu einer Gruppe, die
Empfänglichen sind also nach Gruppen getrennt. In Satz 1 wird die Rate **nach jeder Ansteckung neu gezogen**
(SATZ.md, Abschnitt 1). Das sind verschiedene Modelle, und Satz 1 sagt über das erste nichts. Formulierungen wie
„manche Menschen sind kurz, andere lang geschützt“ lassen sich leicht im Sinn des ersten Modells lesen.

## 3. Beliebiger oder allgemeiner Ansteckungsverlauf

| Quelle | Inhalt | Verhältnis zu Satz 1 und Folgerung 3 | Stand |
|---|---|---|---|
| **Enatsu, Nakata, Muroya 2012**, [10.1016/j.nonrwa.2012.01.007](https://doi.org/10.1016/j.nonrwa.2012.01.007) | verteilte Verzögerung der Ansteckung, exponentieller Schutz, eigene Sterberaten μ1, μ2, μ3. Global stabil bei μ1·S* ≥ δ·R*; bei 1 < R0 ≤ 1 + μ2/γ für jedes δ | **nächste Arbeit für „eine Schutzdauer plus Krankheitstote“.** Nur Verläufe mit nie fallender Ansteckungsfähigkeit β(a). **Überschneidung, keiner der Sätze enthält den anderen [E].** Bei 2 % Krankheitstoten (Beispiel in SATZ.md) reicht unserer bis R0 = 1,25, ihrer für jedes δ bis etwa 1,02. Bei 0,5 % greift unserer dort nicht, ihrer bis etwa 1,005. Bei kleinem δ gilt ihrer auch für großes R0. Bis R0 = 2 reicht unserer nur mit (Λ), Λ = 8 | [V früher] |
| **Gripenberg 1981**, [10.1090/qam/636238](https://doi.org/10.1090/qam/636238) | beliebige Schutzkurve und beliebiger Verlauf, Konvergenz bei var(h) < 1, jedes R0 > 1 | enthält Mischungen, aber nur zusammen mit passenden Verläufen, nie für **jeden** Verlauf (Vergleich in `schutzverlauf-klasse/SATZ.md`, Abschnitt 11) | [V früher] |
| Chen, Yang, Zhang 2014, [10.3934/mbe.2014.11.449](https://doi.org/10.3934/mbe.2014.11.449) | beliebige Ansteckungsfähigkeit nach Infektionsalter, exponentieller Schutz, Bedingungen an die Raten | eine Schutzdauer | [V früher] |
| Nakata u. a. 2014, [10.55937/sut/1424972727](https://doi.org/10.55937/sut/1424972727) | Übersicht SIRS mit Infektionsalter, auch in der Sterblichkeit, exponentieller Schutz | eine Schutzklasse, global nur unter Bedingungen | [V früher] |
| Meehan, Cocks, Müller, McBryde, [arXiv 1707.03489](https://arxiv.org/abs/1707.03489); Earn, McCluskey, [arXiv 2512.11003](https://arxiv.org/abs/2512.11003) | beliebiger Verlauf, global stabil für R0 > 1, ohne Schutzverlust | Randfall „alle lebenslang geschützt oder tot“ | [V früher] |
| Blyuss, Kyrychko 2010, [arXiv 1201.4587](https://arxiv.org/abs/1201.4587) | beliebig verteilte Schutzdauer, konstante Raten. Theorem 3: global stabil unter anderem nur bei μ > γ | enthält Mischungen, aber nur bei Sterberate über Genesungsrate | [V] |
| Scarabel, Coldwell, Cassidy 2025, [arXiv 2511.09196](https://arxiv.org/abs/2511.09196) | Ansteckung und Schutzverlust nach Infektionsalter, Gammaverteilungen, numerisch. Gleichgewicht und Dauerwelle können nebeneinander bestehen | keine Mischungen, kein globaler Satz in den gelesenen Teilen | [V] |
| Taylor, Carr 2009, [10.1007/s00285-009-0256-9](https://doi.org/10.1007/s00285-009-0256-9) | nach dem Suchauszug ist nur ein Teil wieder empfänglich, und zwar nach **fester** Zeit. Dauerwellen möglich | kein Widerspruch, denn feste Zeiten sind keine Mischung von Exponentialzeiten. Der Teil „manche lebenslang“ ist als Modell also nicht ungewöhnlich | [A], [S] |
| Skakauskas, Ambrazevičius 2023, Nonlinear Anal. Model. Control 28(4), 735–759, [10.15388/namc.2023.28.32230](https://doi.org/10.15388/namc.2023.28.32230) | laut Suchauszug Genesene ohne, mit befristetem und mit bleibendem Schutz, veränderliche Ansteckungsfähigkeit und Raum, nach Angabe der Gegenlese (ebenfalls nur Suchauszug) ohne Geburten und natürliche Todesfälle | **dem Modell nach sehr nah.** Ob dort das Einpendeln im endemischen Gleichgewicht gezeigt wird, ist offen | [S] |

Huo, Yang, Xiang 2019, Peng, Yang 2020 und Muroya, Kuniya, Enatsu 2015 sind weiter nur als Kurzfassung bekannt. Nach den
Kurzfassungen gibt es dort keine Mischung von Schutzdauern, siehe `2026-12-27_schutzverlauf-sirs-neuheit.md`, Abschnitt 8.

## 4. Die Ungleichung (∗) für Mischungen

In den Suchen zu Mischungen von Exponentialzeiten, vollständig monotonen Kernen und Volterra-Gleichungen in der
Epidemiologie kam keine verwandte Ungleichung vor. In der reinen Analysis wurde nicht eigens gesucht.

## 5. Vorschlag für die Texte

**Nennen:** Thieme und van den Driessche 1999 und Stech und Williams 1981 für konstante Raten, Enatsu, Nakata und Muroya 2012 und
Gripenberg 1981 für allgemeinere Verläufe, Meehan u. a. für bleibenden Schutz.

**Nicht schreiben:**
- dass Theorem 5.1 von Thieme und van den Driessche genau unser Fall sei. Der Weg über Theorem 3.1 ist eigene
  Rechnung [E] und sollte vor der Verwendung im Eintrag am Aufsatz geprüft werden;
- dass gemischte Schutzdauern oder Krankheitstote bisher unbehandelt seien;
- den Satz ohne den Zusatz, dass er bei konstanten Raten **weniger** gibt als das Bekannte;
- „für jeden Ansteckungsverlauf“ ohne R0 ≤ 2 (oder 1,5 oder 1,25) und (Λ);
- Sätze, die nach festen Menschengruppen klingen. Vorschlag: „Nach jeder Ansteckung entscheidet der Zufall, ob der
  Schutz kurz, lang oder lebenslang hält.“

**Vorsichtige Fassung auf Englisch:**

> For constant rates and one population, global stability of the endemic equilibrium with several parallel classes of
> recovered individuals and disease-induced deaths, for every R0 > 1, follows from the criterion of Thieme and van den
> Driessche (1999, Theorem 3.1); see also Stech and Williams (1981). Our statement concerns arbitrary admissible infectivity profiles, for which
> we need R0 ≤ 2 and a bound on the longest mean duration; the duration class is drawn anew at each infection. Results
> under other conditions are due to Gripenberg (1981) and Enatsu, Nakata and Muroya (2012). Our literature search was
> limited, and some related papers were not accessible to us.

## 6. Suchwege und Lücken

Gesucht am 27.12.2026 mit Websuche, alphaXiv und PubMed: mehrere Klassen Genesener, Anteile mit bleibendem und
befristetem Schutz, SIS, SIR und SIRS gemischt, Krankheitstote, Infektionsalter, Mischungen von Exponentialzeiten, Modelle mit
Quarantäne. Bei Semantic Scholar nach Titel gesichtet: die 21 verzeichneten Arbeiten, die Thieme und van den Driessche 1999 zitieren, und
die 13 zu El Khalifi und Britton. Dem Titel nach war kein Treffer dabei.

- **Thieme, van den Driessche 1999 wurde diesmal nicht erneut geöffnet**, der Abruf der Autorenfassung wurde hier
  abgelehnt, bei der Gegenlese ebenso. Abschnitt 2 stützt sich auf die Wiedergabe in älteren Berichten. Der genaue Wortlaut von Theorem 3.1 und 5.1,
  besonders ob eine Klasse ohne Schutzverlust erlaubt ist, wurde nicht nachgeprüft.
- **Skakauskas, Ambrazevičius 2023** ist ungelesen, die Seite ist von hier nicht erreichbar. Wichtigste neue Lücke.
- Nicht erreichbar waren auch Taylor, Carr 2009 im Volltext, Saad-Roy u. a. 2025
  ([10.1371/journal.pcsy.0000075](https://doi.org/10.1371/journal.pcsy.0000075)), Bhattacharya, Adler 2012
  ([10.1007/s11538-012-9780-7](https://doi.org/10.1007/s11538-012-9780-7)) und Tapaswi, Chattopadhyay 1996.
- Chen-Charpentier 2024 ([10.3390/appliedmath4020036](https://doi.org/10.3390/appliedmath4020036)), teilweiser und befristeter Schutz mit
  Verzögerung: nur [S], laut Auszug Simulationen.
- Chinesische und japanische Zeitschriften sind kaum erfasst.
- Keine Suche wurde vom Sicherheitsfilter gestoppt.
