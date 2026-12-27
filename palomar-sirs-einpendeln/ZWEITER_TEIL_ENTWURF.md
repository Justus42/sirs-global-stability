# Zweiter Teil von Eintrag 4: Dauerwellen bei fester Schutzdauer

> **NOCH NICHT BEWIESEN.** Stand 27.12.2026, Claude Opus 5.6 (KI). Die Aussage wird gegengelesen, ein Lean-Beweis fehlt.
> Nichts aus dieser Datei steht bisher als Ergebnis im Eintrag. Die Texte unten sind so geschrieben, wie sie **nach** Beweis
> und Prüfung lauten könnten. Vorher nicht übernehmen, nicht zitieren und nicht einreichen.

Grundlage: die Aussage zu `lean/SIRS/FixedProtection/Statement.lean` (Fassung vom 27.12.2026, noch in der Projektablage) und der Literaturbericht `literatur/2026-12-27_feste-schutzdauer-wellen.md` (Pull Request 384). Ändert die Gegenlese die Aussage, sind alle Zahlen und Sätze hier neu abzugleichen.

## 1. Lesefassung, deutsch (ersetzt den Kasten „Lücke, zweiter Teil“)

**3. Gegenbeispiel: Hält der Schutz bei allen gleich lang, gibt es Wellen, die nie aufhören.** Im Beispiel ist jeder genau gleich lang und gleich stark ansteckend, danach eine feste Zeit immun und dann auf einen Schlag wieder voll empfänglich. Für bestimmte Werte wiederholt sich dann dieselbe Welle für immer. In einem Beispiel dauert der Schutz ab der Ansteckung 2,2- bis 2,4-mal so lange wie die ansteckende Zeit, und R0 liegt zwischen 3,2 und 3,6. In anderen Beispielen sind die Ausschläge beliebig groß oder der Schutz beliebig lang.

**Nur die Art des Schutzes macht den Unterschied.** Lässt man in einem solchen Beispiel den mittleren Ansteckungsverlauf, R0, die mittlere Schutzdauer und die Vorgeschichte gleich und ersetzt nur die feste Schutzdauer durch die zufällige des gewöhnlichen SIRS-Modells, pendelt sich die Infektion ein.

**In Zahlen (gerechnet, nicht bewiesen):** 10 Tage ansteckend, danach 13 Tage immun, R0 = 3,37. Alle 33 Tage kommt dieselbe Welle. Empfänglich sind abwechselnd 21 % und 41 %, im Gleichgewicht wären es 30 %.

**Was das nicht heißt.** Das Beispiel ist künstlich, weil alle exakt gleich lang ansteckend und geschützt sind. Der Satz sagt nicht, dass jeder Start in eine Welle führt, und nicht, ob die Welle eine Störung übersteht. Er sagt auch nicht, für welche Werte es Wellen gibt. Für echte Krankheiten folgt nichts.

**Was andere schon hatten.** Dass es in diesem Modell Dauerwellen gibt, ist im Wesentlichen seit Anfang der 1980er Jahre bekannt (Hethcote, Stech und van den Driessche 1981, Diekmann und Montijn 1982). Gonçalves, Abramson und Gomes haben 2011 genau dieses Modell am Rechner untersucht. Auch die Formel für die Welle ist bekannt, aus einem anderen Fach (Wellen im Volterra-Gitter). Neuheit wird nicht behauptet.

## 2. `EXPLAINER.md`, englisch

Ersetzt den Absatz „This depends on the kind of protection“ samt Kommentar „LÜCKE“:

> **This depends on the kind of protection.** If protection lasts exactly the same time for everybody, there are waves that never end. This, too, is proved in Lean, for an example: everybody is infectious for exactly one unit of time, always equally strongly, then immune for a fixed time, and then fully susceptible at one stroke. For suitable values the same wave repeats itself forever. In one example protection, counted from the infection, lasts between 2.2 and 2.4 times as long as the infectious period, and *R₀* lies between 3.2 and 3.6. Others have arbitrarily large swings or arbitrarily long protection.
>
> **Only the kind of protection makes the difference.** Keep the mean infectivity at every time after the infection, *R₀*, the mean time of protection and the past of such an example, and replace only the fixed time by the random one of the ordinary SIRS model. Then the infection settles.
>
> In numbers (computed, not proved): infectious for 10 days, then immune for 13 days, *R₀ = 3.37*. The same wave returns every 33 days, and the susceptible fraction swings between 21% and 41%; at the equilibrium it would be 30%.
>
> The example is artificial. The theorems do not say for which values there are waves, whether a wave survives a disturbance, or that other starts lead to one. In our simulations the wave of the example attracts nearby courses, while some with longer protection are unstable.

Zusätzlicher Punkt unter „What others have proved“ (nach Abschnitt 5 von Pull Request 384):

> - **Waves with protection of fixed length.** Sustained oscillations in this class of models have been known since the early 1980s (Hethcote, Stech and van den Driessche 1981; Diekmann and Montijn 1982). The case of fixed infectious and fixed immune periods was studied numerically by Gonçalves, Abramson and Gomes (2011). Gripenberg (1980) proved that periodic solutions exist in an epidemic model without lasting protection; we have not read this paper and do not know whether it covers a fixed time of protection. The wave used here solves the equation for travelling waves of the Volterra lattice (Kac and van Moerbeke 1975), whose elliptic solutions are known (Veselov 1987, as cited by Petrera, Pfadler and Suris; Berntson 2017). A related equation has an explicit elliptic solution by Nakata (2020). We make no claim of novelty.

„What is not covered“: „Protection of fixed length“ ersetzen durch „For protection of fixed length: stability of the waves, other starts, for which values there are waves, births and deaths, networks“.

## 3. Abstract, englisch

Neuer Punkt nach „2. Networks“:

> 3. Protection of fixed length. If everybody is infectious for exactly the same time and then immune for exactly the same time, there are examples in which the same wave repeats itself forever, with arbitrarily large swings. In one of them protection lasts 2.2 to 2.4 times as long as the infectious period and R0 is between 3.2 and 3.6. Replace only the fixed time of protection by that of the ordinary SIRS model with the same mean, and the infection settles. We do not say whether the waves are stable or for which values they occur.

Der Satz „There is no further condition on how long infection and protection last.“ gehört dann an das Ende von Punkt 2 mit dem Zusatz „In 1 and 2“.

Der Satz „The kind of protection matters: … (Diekmann and Montijn 1982).“ fällt weg. Unter „Known before“ kommt dazu:

> Waves in models with protection of fixed length have been known since the early 1980s (Hethcote, Stech and van den Driessche 1981; Diekmann and Montijn 1982), and the formula for the wave is known from the Volterra lattice.

**Deutsch:** 3. Feste Schutzdauer. Sind alle genau gleich lang ansteckend und danach genau gleich lang immun, gibt es Beispiele, in denen sich dieselbe Welle für immer wiederholt, mit beliebig großen Ausschlägen. In einem davon dauert der Schutz 2,2- bis 2,4-mal so lange wie die ansteckende Zeit, und R0 liegt zwischen 3,2 und 3,6. Ersetzt man nur die feste Schutzdauer durch die des gewöhnlichen SIRS-Modells mit demselben Mittel, pendelt sich die Infektion ein. Ob die Wellen stabil sind und für welche Werte es sie gibt, sagen wir nicht.

## 4. Titel

Mit dem zweiten Teil ist „When“ beantwortet: Die Art des Schutzes entscheidet mit. Der Titelvorschlag kann bleiben, nennt die Wellen aber nicht. Möglicher Zusatz statt des bisherigen:

> When does an infection with waning immunity settle? Convergence for ordinary SIRS protection, permanent waves for protection of fixed length

## 5. Lean-Dateien und Metadaten

| Vorschlag für den Namen im Eintrag | Aussage in `SIRS.FixedProtection` | Warum |
|---|---|---|
| `wave_in_numbers` | `WaveInNumbers` | das Beispiel, das im Text steht |
| `waves_exist` | `WavesExist` | beliebig große Ausschläge, beliebig langer Schutz |
| `only_the_distribution_matters` | `OnlyTheDistributionMatters` | verbindet beide Teile |
| `past_determines_course` | `UniqueCourse` | die Welle ist der einzige Verlauf zu ihrer Vergangenheit |

`OrdinaryCase` (die Gleichungen sind mit dem Schutz des SIRS-Satzes dasselbe Modell) am besten auch aufnehmen, weil sonst nur der Text sagt, dass beide Teile vom selben Modell handeln.

Neue Quellen in `formalization.yaml`, je mit Lesestand aus Pull Request 384:

| Quelle | Gelesen |
|---|---|
| Diekmann, Montijn 1982 (schon enthalten, Notiz anpassen: genau diese Modellklasse, dort zweigen periodische Lösungen ab) | Vorabdruck |
| Hethcote, Stech, van den Driessche 1981 (schon enthalten) | nein |
| Gripenberg 1980, 10.1007/BF00276986 | nein |
| Gonçalves, Abramson, Gomes 2011, 10.1140/epjb/e2011-20054-9, arXiv 0912.1250 | ja |
| Nakata 2020, 10.1007/s10884-018-9681-z, arXiv 1801.09244 | arXiv-Fassung |
| Kac, van Moerbeke 1975, Adv. Math. 16, 160–169 | nein |
| Veselov 1987, Theor. Math. Phys. 71(1), 154–159 | nein, zitiert nach Petrera, Pfadler, Suris |
| Petrera, Pfadler, Suris, arXiv 1409.1741 | einschlägiger Abschnitt |
| Berntson 2017, Dissertation, University College London | einschlägiger Abschnitt |

## 6. Vor der Übernahme

- [ ] Gegenlese der Aussage fertig, Änderungen hier nachgezogen.
- [ ] Lean-Beweis fertig und von einer anderen Sitzung geprüft.
- [ ] Pull Request 384 auf `main`.
- [ ] Texte oben übernehmen, Lean-Dateien, Vergleichsdatei und Prüfskripte ergänzen, `scope`, `alignment` und `review` anpassen, diese Datei löschen.
- [ ] Bild: rechts daneben die Welle zeigen oder ein zweites Bild, als gerechnet gekennzeichnet.
- [ ] Neue Lesefassung an den Koordinator, danach Titel und Abstract an Justus.

## 7. Wortlaut, der leicht falsch wird

- **„Bei fester Schutzdauer gibt es immer Wellen“ ist falsch.** Es gibt sie für bestimmte Werte, und auch dort kann ein anderer Start anders verlaufen.
- **Schutz und Immunität trennen.** 2,2 bis 2,4 zählt ab der Ansteckung. Die immune Zeit danach ist nur 1,2- bis 1,4-mal so lang wie die ansteckende.
- **Beliebig große Ausschläge und die Werte im Zahlenbeispiel gehören nicht zusammen.** Bewiesen werden soll dort mindestens das 1,5-Fache.
- **Stabilität:** nur Simulation. Bei längerem Schutz waren die gerechneten Wellen instabil.
- **Die Formel nicht als eigene ausgeben**, und nicht schreiben, die Wellen würden hier erstmals gezeigt oder eine offene Frage sei beantwortet.
