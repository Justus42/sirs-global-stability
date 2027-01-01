# Prüfung des Lean-Beweises „gemischter Schutz pendelt sich für jedes R0 ein“

1.1.2027, Prüfer: Claude Opus 5.6 (KI), andere Sitzung als der Verfasser und als der Leser der Aussage (PR 447), an Aussage und Beweis nicht beteiligt.
**Geprüfter Stand:** `gegen-51958bd.patch` auf `51958bd7f80497f5e4983275d2af7d8fcc78904f` (Kopf von PR 435, noch offen). Einen eigenen Pull Request gab es noch nicht. Das Urteil hängt deshalb an diesen Prüfsummen (auch in `code/schutzverlauf-mischungen-alle-lean/results/sha256.txt`):

| Datei | sha256 |
|---|---|
| `StatementAll.lean` | `16445d5d835141bafdabff13558ca5d4e3f26d538dc71897b8e4137014394a25` |
| `Pointwise.lean` | `3e307150ca0473b157e75a8eb8f1e5f25fb93ee52d7db243a663769b4786939d` |
| `Shape.lean` | `a7ff0528f57754d4e81285438fc85d6b1848fa97db29d0e5aea333d520ed7312` |
| `EnergyAll.lean` | `753916dedb0c71f5b8087ede44dfb7afc8ccf18e2cb01a87f15dd0bee693a631` |
| `MainAll.lean` | `a1c2159c262e85e8c0507a9977d78bdb512682f19ba388ac5e7c943757b8ca8d` |
| `BEWEIS.md` | `3555b04334613287f3c6b6c3155ffee7c630739a1a880636286cc5fce4531c37` |

Die Dateien im Patch sind bytegleich mit den einzeln abgelegten. Der Zweig des Verfassers (`68fd796`, als Bündel abgelegt) hat dieselben fünf Lean-Dateien, dazu nur PR 436 und einen geänderten Satz in `SATZ.md`. Eigene Dateien: `code/schutzverlauf-mischungen-alle-lean/`.

## 1. Urteil

**Bestanden. `settlingAlways` sagt, was der Klartext sagt, ohne versteckte Voraussetzung, und ist ohne Lücke bewiesen. Am Lean-Code ist nichts zu ändern.** Ein Satz im Handbeweis-Text sollte vor dem Merge ergänzt werden (Abschnitt 6, Punkt 1). Er betrifft Lean nicht. Offen ist der GitHub-Lauf.

| Punkt | Ergebnis |
|---|---|
| Modell dasselbe wie in PR 435 | **hält**, Abschnitt 2 |
| Keine versteckt stärkeren Voraussetzungen | **hält**, Abschnitt 2 |
| Voraussetzungen zusammen erfüllbar, auch da, wo der alte Satz nicht greift | **hält**, in Lean bewiesen, Abschnitt 3 |
| Eigene Fassung in einfachen Begriffen folgt aus dem Satz | **hält**, Abschnitt 3 |
| Beweis von Hand nachgerechnet, `BEWEIS.md` gleich Lean | **hält**, Abschnitt 4 |
| Bau der ganzen Bibliothek im Container | **hält**, ohne Fehler. Die einzige Warnung aus dem Repo kommt aus einer alten Datei (`CertificateData/Variation.lean`) |
| Bau in GitHub Actions (Protokoll, Abschnitt 4, Punkt 1) | **offen**, es gibt noch keinen Pull Request |
| Kein `sorry`, kein `native_decide`, nur propext, Classical.choice, Quot.sound | **hält**, über alle benutzten Dateien von `SIRS`, auch die aus PR 435 |
| `source_check.py`, `leanchecker` für alle fünf Dateien | **hält** |
| `module` als erste Zeile | **hält**, in allen fünf und in jeder anderen Lean-Datei unter `lean/` |
| Gegenproben fallen auf | **hält**, Abschnitt 5 |

**Nicht geprüft:** der Beweis von PR 435. Den hat eine andere Sitzung geprüft (PR 439). Der neue Satz benutzt daraus das Modell, `settles_of_gap` und Hilfssätze. Lean nimmt auch diese Dateien an. Den Handbeweis in `SATZ.md` habe ich nur mit der schon gelesenen Fassung verglichen. Prüfer und Verfasser sind dasselbe KI-Modell. Kein Mathematiker hat das gelesen. Neuheit habe ich nicht untersucht.

**Umfang:** fünf neue Lean-Dateien, je eine Zeile in `lean/SIRS.lean` und `lean/README.md`, `BEWEIS.md`, der Ordner des Handbeweises und Punkt 10 in `versuche/schutzverlauf-mischungen.md`. Keine Datei aus PR 435 ist geändert, außer den beiden Listen und `versuche/`. In den fünf Dateien gibt es kein `axiom`, `set_option`, Makro, keine eigene Notation und keine Instanz. Mit `main` (`f63ce66`) und mit dem Kopf von PR 436 (`fc55457`) lässt sich alles ohne Konflikt zusammenführen.

## 2. Ist die starke Aussage wirklich so stark?

`StatementAll.lean` definiert nur `SettlingAlways`, auf dem unveränderten Modell aus `Statement.lean`. Gegen `Settling` fehlen genau die zwei Bedingungen `R0 ≤ 10` und `LongestBounded`, sonst ist jede Zeile gleich. `settlingAlways` hat genau diesen Typ und keine weitere Annahme. `Extra.lean.txt` schreibt die Aussage mit allen Teilen von `Valid`, `R0` und `Infected` aus, und Lean bestätigt, dass das dasselbe ist.

| Klartext | Lean | Urteil |
|---|---|---|
| nach jeder Ansteckung wird eine von endlich vielen Schutzarten ausgelost | `n` Arten mit Anteilen `w i ≥ 0`, Summe höchstens 1. Der Rest hat nach der ansteckenden Phase keinen Schutz | gleich. Die Arten beginnen erst **nach** einer ersten Phase, die für alle mit derselben Rate `c` endet |
| jede endet mit konstanter Rate oder nie | `γ i ≥ 0` | gleich |
| Geburten, natürliche Todesfälle | Rate `m ≥ 0`, gleich viele Geburten wie nötig für die Bevölkerungszahl 1 ohne Krankheitstote | gleich. Der Zustrom ist konstant |
| lebenslanger Schutz, Krankheitstote | Arten mit `γ i = 0`, und dann verlangt `0 < γ i + m`, dass `m > 0` ist | gleich, **aber nur mit Geburten und natürlichen Todesfällen**. Der Tod kommt am Ende der ansteckenden Phase, was dasselbe ist wie eine Sterberate währenddessen |
| beliebiger beschränkter Ansteckungsverlauf bis zum Ende des Schutzes | `lam` messbar, ≥ 0, höchstens ein festes Vielfaches der Wahrscheinlichkeit, noch geschützt zu sein | gleich. Nichts über Stetigkeit oder Variation |
| R0 > 1 | R0 = ∫ lam, keine obere Grenze | gleich |
| Infektion vorhanden | die Ansteckungskraft aus der Vergangenheit ist nicht fast überall 0 | gleich, wenn man es so liest: Die früher Angesteckten müssen noch jemanden erreichen können |
| jeder Verlauf pendelt sich ein | jede Lösung zu jeder zulässigen Vergangenheit: S → 1/R0, F → (R0 − 1)/T, T mittlere Schutzdauer | gleich. Dass es zu jeder Vergangenheit genau einen Verlauf und nur ein Gleichgewicht mit Infektion gibt, steht in PR 435 |

**Was „jeder Verlauf“ heißt.** Der Start ist durch frühere Ansteckungen gegeben: eine beschränkte Rate von Ansteckungen vor der Zeit 0, nach denen zur Zeit 0 höchstens alle geschützt sind. Ein Start mit Menschen, die ohne frühere Ansteckung geschützt sind (etwa geimpft), ist vom Wortlaut nicht erfasst. Das ist in PR 435 genauso.

**Warum der Satz ohne Bedingung gelten kann.** Der Schutz nach der gemeinsamen ersten Phase ist eine Mischung von Exponentialverteilungen. Solche Mischungen streuen mindestens so stark wie eine einzelne Exponentialverteilung. Dauerwellen kennt man bei fast fester Schutzdauer, und die lässt sich so nicht bilden. In der linearen Näherung habe ich von Hand nachgerechnet, dass keine Schwingung um das Gleichgewicht anwächst.

## 3. Eigene Fassung in Lean

`Plain.lean.txt` schreibt das Modell neu auf, ohne einen Begriff aus `SIRS/`. Alles ist bewiesen, mit nur den drei üblichen Axiomen.

- Die Krankheitstoten haben einen **eigenen Anteil** `α` statt einer Schutzart mit γ = 0. Die Wahrscheinlichkeit, noch geschützt zu sein, steht als **geschlossene Formel** da (`prot`). `prot_eq` und `mean_eq` beweisen, dass sie und ihr Mittelwert gleich `stillProtected` und `duration` aus dem Repo sind.
- `settles`: der Hauptsatz in diesen Begriffen, mit allen Ansteckungen in einer Funktion auf der ganzen Zeitachse.
- `ordinary`: bei konstanter Ansteckungskraft β in der ersten Phase gibt es zu jeder zulässigen Vergangenheit mit Infektion Funktionen x, y, z_i und M (empfänglich, ansteckend, geschützt, an der Krankheit gestorben und noch nicht ersetzt), die die üblichen Differentialgleichungen lösen. Die Lebenden x + y + Σz_i erfüllen N' = m − mN − cαy. Für β > c + m gehen x gegen (c + m)/β und y gegen den passenden Endwert. Das ist das gewohnte Lehrbuchmodell.

`Extra.lean.txt`:

- `contains_settling`: Der alte Satz folgt aus dem neuen.
- `not_empty`: Zu **jeder** zulässigen Mischung und **jedem** R0 > 1 gibt es Verläufe, auf die der Satz zutrifft. Er ist nirgends leer.
- `rare`, `rare_new`: ein Prozent lebenslang geschützt, ein Prozent gestorben, der Rest ein Jahr geschützt. Die alte Bedingung ist dort schon bei R0 = 2 verletzt, der neue Satz gilt auch bei R0 = 50.
- `infected_needed`: Ohne frühere Infektion ist die Aussage falsch, die Voraussetzung ist also nötig.

Die Hilfsbeweise in diesen beiden Dateien sind von mir. Sie sind Kontrollen und kein Teil des Ergebnisses.

## 4. Beweis

Jeder Schritt von Hand nachgerechnet, mit `BEWEIS.md` verglichen, kein Fehler gefunden:

1. `pointwise`: Aus ln x ≥ 1 − 1/x, dem Mittel zweier Glieder und Z = θe + b − B folgt 𝓡 ≥ (t − τ)² + (b − B)², und das ist mindestens (S − ρ)²/8. Der Fall θ = 0 (Lean setzt Z/θ = 0) ist richtig behandelt, weil dann auch Z = 0 verlangt ist.
2. `split`: reine Umformung, Vorzeichen stimmen.
3. `energy_deriv`, `div_mean_le`, `energy_le`: Ableitung richtig, das harmonische Mittel ist höchstens das arithmetische, die Energie ist nach oben beschränkt. Mehr wird nicht gebraucht.
4. `later_bound`: Σ p_i e^(−g_i t) ist log-konvex, also greift `small_shape_bound` aus `SIRS/GammaProtection/`. Was zu Beginn schon geschützt war, klingt exponentiell ab und ist integrierbar. Der Fall ohne jeden späteren Schutz steht in `Numbers.gap` gesondert.
5. `gap_always`: Die Konstante hängt nicht von der Zeit ab. `b + θe = 1` ist die Gleichung des Gleichgewichts.

**Warum er so kurz ist:** Die schwere Arbeit steckt in vorhandenen Sätzen (`small_shape_bound`, `settles_of_gap`), und neu ist vor allem die Ungleichung in Schritt 1. Die Angabe in `BEWEIS.md`, dass `Poly.lean`, `Scalar.lean` und `Key.lean` nicht eingehen, stimmt: Ich habe alle im Beweis benutzten Sätze von Lean auflisten lassen, aus diesen drei Dateien ist keiner dabei.

## 5. Gegenproben

`gegenproben.sh`: 18 gezielte Änderungen, **alle fallen auf**. In der Aussage: zulässige Zahlen, Infektion, Schranke der Ansteckung oder zulässige Vergangenheit weggelassen, R0 ≥ 1 statt > 1, falscher Grenzwert von S und von F. Im Beweis: falsche Konstante, Gleichgewicht nicht vorausgesetzt, Log-Konvexität oder Mittelungleichung umgedreht, negative Anteile, Anteile über 1, Vorzeichen der Energie, Empfängliche dürfen 0 erreichen und weitere. Ein eingepflanztes `sorry` in `gap_always` taucht beim Hauptsatz als `sorryAx` auf. Unverändert läuft alles durch. Das zeigt, dass der Beweis diese Stellen braucht, nicht in jedem Fall, dass die geänderte Aussage falsch ist. Beim falschen Vorzeichen der Energie bricht Lean mit Zeitüberschreitung ab, statt den Widerspruch zu nennen.

`mischung.py` (Gleitkomma, nur ein Hinweis): 24 zufällige Mischungen mit vier Arten, immer mit lebenslangem Schutz oder Tod, R0 bis 56, kurze Zeitfenster der Ansteckung. In 15 Fällen ist die alte Bedingung verletzt, in 8 ist R0 > 10. Alle pendeln sich im Gleichgewicht des Rechenschemas ein. Dessen Wert von R0·S liegt bis 1,25 statt bei 1, das kommt von der Schrittweite. Die Kontrolle mit Schutz in 30 gleichen Schritten, den der Satz nicht erfasst, schwingt bei R0 = 2 und 3 weiter.

## 6. Befunde zu den Texten

1. **`SATZ.md`, Folgerung 3 im Netz (vor dem Merge ergänzen, ein Satz).** Die beiden Gegenlesungen betreffen die Fassung `d6ec42d9…`. Danach kamen nicht nur Worte hinzu: Die Behauptung für Krankheitstote **im Netz** und ihr Beweis („Folgerung 3, Netz“) sind neu. Eine Gegenlese hatte gesagt, der Netzfall fehle. Im Kopf steht aber „Ihre Hinweise betreffen den Wortlaut und sind eingearbeitet“. Vorschlag: „Neu seitdem und noch von niemandem gelesen: Folgerung 3 im Netz.“ Beim Überfliegen habe ich keinen Fehler gesehen, geprüft ist das nicht. Mit Lean hat es nichts zu tun.
2. **`BEWEIS.md`, Abschnitt 1 (Vorschlag).** Ein Halbsatz zum Start: „Vergangenheit“ heißt beschränkte Rate früherer Ansteckungen, zur Zeit 0 höchstens alle geschützt. Wer ohne Ansteckung geschützt ist, etwa durch Impfung, kommt nicht vor.
3. **`lean/README.md`.** „no other session has checked it yet“ stimmt nach dieser Prüfung nicht mehr. Das gilt auch für die Zeile zu PR 435.

**Für jede Kurzfassung:** „in Lean bewiesen“ gilt für **eine** Bevölkerung, **endlich viele** Arten und R0 > 1. Lebenslanger Schutz und Krankheitstote nur mit Geburten und natürlichen Todesfällen, Ansteckung nach der Zahl der Ansteckenden und nicht nach ihrem Anteil an den Lebenden. Über Netze, Geschwindigkeit und lokale Stabilität sagt der Lean-Satz nichts. „Jede Schutzdauer“ wäre falsch: Fast feste Dauern sind keine solche Mischung.

## 7. Wiederholen

`check.sh PFAD/ZU/lean` (Typ, Axiome, `leanchecker`, rund 1 Minute) und `gegenproben.sh PFAD/ZU/lean Plain.lean.txt` (rund 2 Minuten) brauchen Lean 4.37.1 und einen fertigen `lake build SIRS.MixedProtection.MainAll`. `python3 mischung.py` braucht NumPy. Ausgaben in `results/`.
