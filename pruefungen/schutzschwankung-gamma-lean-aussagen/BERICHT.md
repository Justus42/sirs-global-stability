# Prüfbericht: Lean-Aussagen „Schwankung der Schutzdauer“ und „Gammaverteilung mit Form höchstens 2“

27.12.2026, Claude Opus 5.6 (KI), eigene Sitzung, an Aussagen, Handbeweisen und Skizzen nicht beteiligt. Dieselbe Sitzung hat die Aussage zur festen Schutzdauer geprüft (`../feste-schutzdauer-lean-aussage/`).

Geprüft (Anfang der sha256):

- **A:** `lean/SIRS/ProtectionSpread/Statement.lean`, zuerst `7c92cae5` (Commit `904cbdb`), dann die endgültige Fassung **`a5ad8982`** (Zweig `claude/project-thread-tij197`, Stand `84c3b8e`). Dazu `AUSSAGE.md` (`45415574`) und `BEWEIS.md` (`051b06d3`) in `verallgemeinerung/schutzschwankung-lean/`.
- **B:** `Statement.lean` (`a908bf27`, vorgesehen für `lean/SIRS/GammaProtection/`) und `AUSSAGE.md` (`2adc5c1f`), noch nicht im Repo.
- Verglichen mit `verallgemeinerung/schutzverlauf-verstaerkung/SATZ.md` (PR 383, Stand `bc872e9`).

Reihenfolge: jeweils zuerst nur die Lean-Datei, dann die Texte. Beide Dateien übersetzen, `source_check.py` ohne Beanstandung. Die beiden Hauptaussagen, `Settling` und `WavesExist`, habe ich in Lean nicht bewiesen. Sie bleiben „behauptet“.

## Urteil

**A: So beweisen.** In der ersten Fassung fehlte eine Zeile: Der Text sagte, die Vergangenheit gehöre zur selben Welle, Lean verlangte es nicht. Mit `past_fits` ist das behoben. Die Falle aus `FixedProtection` gibt es hier nicht (Abschnitt 2).

**B: So beweisen. Am Lean-Code ist nichts zu ändern.** Zusammen ergeben beide Dateien wirklich die genaue Grenze k = 2, sobald beide bewiesen sind.

Falsch, unerfüllbar oder aus einem banalen Grund wahr ist nichts. Beide Beweiswege tragen. Drei Stellen der Gamma-Skizze sind dort nur behauptet, hier stehen kurze Begründungen (Abschnitt 6).

**Ein Texthinweis, nicht dringend:** „In einfachen Worten“ in der `AUSSAGE.md` zu A sagt nicht, dass es nur um R0 knapp über 1 geht (bis zu einer Schranke, die von der Verteilung abhängt). Weiter unten steht es richtig.

Kennzeichnung: **(L)** in Lean bewiesen, `code/`, nur die drei üblichen Axiome. **(H)** selbst von Hand nachgerechnet. **(R)** selbst gerechnet, ohne Fehlerschranken, nur ein Hinweis. **(G)** nur gelesen.

---

# Teil A: Schwankung der Schutzdauer

## 1. Was die Lean-Datei sagt, in eigenen Worten

Eine Bevölkerung ohne Geburten und Todesfälle. Wie lange jemand ab der Ansteckung geschützt ist, folgt einer beliebigen Verteilung μ auf [0, ∞) mit endlichem, positivem Mittel. Q(a) ist die Wahrscheinlichkeit, nach der Zeit a noch geschützt zu sein.

- Ist das Mittel von sin(ωζ) für kein ω > 0 negativ und die Varianz endlich, schwankt die Schutzdauer um mindestens √(π²/8 − 1) ihres Mittels. Diese Schranke wird angenommen.
- Ist es für ein ω negativ, gibt es zu jedem R zwischen 1 und einer angegebenen Schranke einen zulässigen Ansteckungsverlauf mit R0 = R und eine Vergangenheit, nach der S und F für immer mit Periode 2π/ω schwingen.
- Folgerungen: Dauerwellen bei Schwankung bis 48,34 % und bei jeder Gammaverteilung mit Form k > 2, jeweils für R0 knapp über 1.

`AUSSAGE.md` sagt dasselbe, bis auf den Texthinweis oben.

| Prüfpunkt | Befund | Art |
|---|---|---|
| Q aus der Verteilung | richtig für jede Verteilung, auch mit Punktmassen: „noch geschützt“ heißt ζ > a | H |
| Mittel = ∫Q | richtig | L (`meanDuration`) |
| Punktmasse bei 0 | zulässig: Ein Teil der Angesteckten ist gar nicht geschützt, Q(0) = q < 1 | L (`mass_at_zero`) |
| Immer Schutzdauer 0 | durch `mean_pos` ausgeschlossen | H |
| Unendliches Mittel | durch `integrable` ausgeschlossen. Ohne diese Zeile wäre das Integral in Lean 0, also unbrauchbar | H |
| Unendliche Varianz | bei `LeastVariation` und `LittleVariationGivesWaves` ausgeschlossen, bei `WavesExist` erlaubt und dort unschädlich | H |
| Feste Schutzdauer | ergibt genau `fixedTime r`, Schwankung 0 | L (`fixedTimeCase`) |
| Zahl 0,4834 | 0,4834 < √(π²/8 − 1) < 0,4835 | L (`bound_value`) |
| `LittleVariationGivesWaves` | folgt allein aus `LeastVariation` und `WavesExist` | L (`little_of`) |
| Form k > 2 | Schwankung 1/√k. Negatives Sinusmittel genau dann, wenn kπ/2 > π | H |
| `waveBound` | stimmt mit Satz 2 in `SATZ.md` überein | H |

**Schließt die Aussage eine Annäherung ans Gleichgewicht aus?** Ja. S und F sind periodisch und haben keinen Grenzwert. **Banal wahr?** Nein. Beim gewöhnlichen SIRS (k = 2) gibt es nach dem SIRS-Satz keine Welle, die Aussage unterscheidet also wirklich zwischen Verteilungen.

## 2. Die Zeile `past_fits`

Endgültig: `past_fits : ∀ u ∈ Ico (-p) 0, J₀ u = S (u + p) * F (u + p)`. Sonst hat sich an der Datei nichts geändert (verglichen).

- **Warum sie nötig war (L, `past_need_not_fit`, gegen die erste Fassung):** Wirkt eine Ansteckung höchstens die Zeit r nach und ist die Periode länger als r, ließen sich in der Vergangenheit Ansteckungen streichen, und es war immer noch eine „Welle“ im Sinn der Datei. Die Vergangenheit gehörte dann nicht zu ihr.
- **Was sie leistet (L, `past_is_wave`):** Mit `past_periodic` legt sie die ganze Vergangenheit fest, nicht nur die letzte Periode. Es ist die rückwärts fortgesetzte Welle.
- **Keine Falle wie in `FixedProtection` (H):** Dort verlangt `past_eq_zero`, dass vor der Zeit −r niemand angesteckt wurde. Ist p > r, widerspricht das einer positiven Welle auf ganz [−p, 0). Hier gibt es keine solche Bedingung. Die rückwärts fortgesetzte Welle ist immer zulässig: nicht negativ, beschränkt, und der geschützte Anteil zur Zeit 0 ist 1 − S(0) < 1. Das gilt auch bei fester Schutzdauer r mit p > r, weil nur die Zeit seit −r zählt.
- **`HasWave` wird dadurch nicht enger (H):** Aus jeder Welle im alten Sinn entsteht eine im neuen. Man setzt die Gleichungen zur Zeit t + np an und lässt n wachsen. Der Beitrag der alten Vergangenheit ist höchstens C·∫Q über [t + np, ∞) und geht gegen 0, für die Ansteckungskraft ebenso wegen `lam` ≤ C·Q. Übrig bleiben die Gleichungen mit der rückwärts fortgesetzten Welle. `GammaWaves` und `NoWave` bedeuten also mit und ohne die Zeile dasselbe.
- `FixedProtection` hat jetzt eine eigene Fassung nur für u in (−r, 0) (`f4598fd6`). Diese Zeile ist richtig, weitere Änderungen dort habe ich nicht geprüft.

## 3. Beweisweg A

**Abschnitt 1 (`LeastVariation`), alle vier Schritte und das Schärfebeispiel: richtig (H).** In Schritt 3 genügt Σ 1/n² über ungerade n = π²/8, das gibt sogar |C| ≤ L²/π.

**Abschnitt 2 (`WavesExist`), Schritte 1 bis 6: richtig (H).** Besonders angesehen:

- Schritt 2: z liegt genau dann in der offenen Halbkreisscheibe, wenn R < `waveBound`. Die Sehne durch 1 gibt 0 < ε < 1 und 0 < d < π/ω. h muss so klein sein, dass auch z/β in der Scheibe liegt. Bei Form 2,2 ist das eine echte Bedingung, die Skizze nennt sie.
- Schritt 3: Weil ωk/2π irrational ist, hat das Polynom für g nur bei n = 0, ±1 Nullstellen, und χ_n ist nie 0.
- Schritt 4: Jedes n schließt höchstens ein τ aus, abzählbar viele also kein ganzes Intervall. Λ_n → 1 gibt die gleichmäßige untere Schranke.
- Schritt 5: Die Ableitung ist diagonal, beschränkt und nach unten beschränkt, also umkehrbar. Das Argument für reelle Lösungen stimmt, weil die Lösung in der Nähe von 0 eindeutig ist.

**Gerechnet (R):**

- Angriff auf `LeastVariation` als lineares Programm: kleinstes E ζ² bei Mittel 1 ist 1,2302, 1,2327 und 1,2321 je nach Gitter, die Schranke ist π²/8 = 1,2337. Die kleine Unterschreitung kommt vom endlichen Gitter für ω, bei feinerem Gitter schrumpft sie. Lockert man die Bedingung um 0,05, fällt der Wert auf 1,179.
- Wellen nach dem Beweisweg gebaut für Gamma 3, Gamma 2,2, eine Verteilung mit Punktmassen bei 0, 2 und 3,1 und die feste Dauer 2. Die Gleichungen stimmen in allen vier Fällen bis auf höchstens 1,4·10⁻¹⁰. Mit absichtlich verschobenem Verlauf ist der Fehler 5·10⁻⁴ oder größer.

---

# Teil B: Gammaverteilung mit Form höchstens 2

## 4. Was die Lean-Datei sagt, in eigenen Worten

Dasselbe Modell, die Schutzdauer ist gammaverteilt mit Form k und Rate r. Ist k ≤ 2 und R0 > 1, läuft nach jeder zulässigen Vergangenheit mit Infektion jeder Verlauf gegen S = 1/R0 und F = (R0 − 1)/(k/r), egal wie der Ansteckungsverlauf aussieht. Also gibt es dort keine Dauerwelle. Dazu: genau ein Verlauf je Vergangenheit (für jedes k), genau ein konstanter Zustand mit Infektion und drei Kontrollen. `AUSSAGE.md` sagt dasselbe.

| Prüfpunkt | Befund | Art |
|---|---|---|
| k genau 2 | eingeschlossen und richtig: genau das gewöhnliche SIRS mit c = d = r | H |
| k klein | richtig. Q(0) = 1 und Q > 0 überall, auch wenn die Dichte bei 0 unendlich wird | H |
| `OneEquilibrium`, konstanter Zustand | richtig, auch die Rückrichtung | L (`constant_state`) |
| `OneEquilibrium`, konstante Vergangenheit | zulässig, geschützt ist der Anteil 1 − 1/R0 < 1 | H |
| `MeanAndVariation`, `SpecialShapes` | richtig. Bei k = 1 e^(−ra), bei k = 2 (1 + ra)e^(−ra) | H |
| `ExampleTheorem` | erfüllbar für alle k, r, R und τ: ein Block nach der Zeit τ, konstante kleine Vergangenheit | H |
| `ExactlyOneCourse` | richtig. Fixpunkt auf kurzen Zeiten, F beschränkt durch `F_bounded` | H |
| Alle am Anfang geschützt, S(0) = 0 | erlaubt und unschädlich, weil sofort Leute aus dem Schutz zurückkehren | H |

**Simulation (R):** zufällige Ansteckungsverläufe aus ein bis zwei Blöcken, zufällige Vergangenheit, R0 zwischen 1,2 und 8. In allen 240 Läufen mit k ≤ 2 pendelt es sich ein, 5 davon brauchen länger als 1000 Zeiteinheiten. Sie treffen das Gleichgewicht des Rechenschemas auf 6·10⁻⁵ genau. Dieses liegt bei sehr kleinem k merklich neben 1/R0, das ist der Fehler der Schrittweite. Gegenprobe mit k zwischen 5 und 8: 3 von 60 Läufen sind auch nach 8000 Zeiteinheiten nicht eingependelt, bei einem davon schwingt S weiter mit 86 % des Gleichgewichtswerts.

## 5. Die drei Fragen aus `AUSSAGE.md`

**Ist `Infected` die richtige Bedingung? Ja (H).** Sie schließt genau den Fall aus, dass die früher Angesteckten später fast nie mehr Ansteckungskraft ausüben. Dann steckt sich niemand mehr an, und S läuft gegen 1. Eine Vergangenheit mit Ansteckungen allein genügt nicht: Sie können schon zu lange her sein, um noch jemanden anzustecken.

**Passt `lam` ≤ C·P auch bei k < 1? Ja (H).** P ist dort bei 0 gleich 1, überall positiv und fällt am Ende exponentiell. Jede beschränkte Kurve, die irgendwann endet, ist zulässig. Der steile Abfall von P bei 0 schränkt nichts ein, weil C frei ist.

**Passen `NoWave` und `GammaWaves` als Gegenstücke zusammen? Ja (L).** Beide benutzen dasselbe `HasWave`.

- `wave_infected`: Die Vergangenheit jeder Dauerwelle enthält Infektion, für jede Verteilung. Das nennt `AUSSAGE.md` noch offen.
- `noWave_of`: Also folgt `NoWave` allein aus `Settling`.
- `border`: Aus `Settling` und `GammaWaves` folgt für jedes k > 0 und r > 0: **Es gibt genau dann bei keinem R0 > 1 eine Dauerwelle, wenn k ≤ 2.**
- `border_settling`: Ebenso pendelt sich genau dann alles ein, bei jedem Ansteckungsverlauf und jedem R0 > 1, wenn k ≤ 2.

**Was die Grenze nicht sagt:** Für k > 2 gibt es Wellen bei **manchen** Ansteckungsverläufen und R0 knapp über 1, nicht bei allen. Und sie gilt für die Gammaverteilung, nicht für jede Verteilung mit derselben Schwankung.

## 6. Beweisweg B

**Alle fünf Schritte tragen (H).** Bezeichnungen wie in der Skizze.

1. **1 < k ≤ 2:** Die Zerlegung P = T·f + β·f′ + N∗f′ stimmt (über die Laplace-Transformierte). **Nur behauptet ist dort, dass N fällt.** Kurzer Weg: φ = −N′ = H − θg + θ²(k−1)g/t hat φ′ = −k(k−1)θ²g/t² ≤ 0 und φ → 0, also φ ≥ 0. Damit ist auch N ≥ 0. ∫N = k(k−1)θ²/2, und bei 0 wächst N nur wie t^(1−k), ist also integrierbar. (R) Die Formel für −N′ stimmt auf 6·10⁻⁴ (Gitterfehler).
2. **0 < k ≤ 1:** 1 = P + u∗P stimmt. **Nur behauptet ist, dass u gegen 1/T fällt.** Es gilt für k < 1 mit w = s/r − 1: N(t) = u(t) − 1/T = ∫_r^∞ e^(−ts)·sin(kπ)w^k / (π(1 − 2w^k cos kπ + w^(2k))) ds. Der Integrand ist nicht negativ, also ist N nicht negativ und fallend, und ∫N = (1−k)/(2k). (R) Die Formel stimmt in sechs Stichproben auf 8 Stellen. Bei k = 1 ist u konstant und N = 0.
3. **Gemeinsames Lemma:** richtig, auch für Verläufe, die nur Lipschitz-stetig sind. Man integriert partiell mit G(s) = M(x(t−s)) − M(x(t)) − m(x(t))(x(t−s) − x(t)) ≥ 0. Der Randterm bei 0 verschwindet, weil G dort quadratisch klein ist.
4. **Energie:** `gap_bound` (k > 1) und `birth_part_nonneg` (k ≤ 1) passen auf den Rest. **Zu beachten:** Die Größe unter dem Logarithmus braucht eine positive untere Schranke, S selbst kann am Anfang 0 sein. Deshalb erst ab einer späten Zeit rechnen, wenn S ≥ s₀ > 0 ist, und die konstante Vergangenheit c so klein wählen, dass c·T < s₀.
5. **Grenzwerte:** Aus S → 1/R0 folgt der Rest. Bei k ≤ 1 genügen Mittel über Zeitfenster und die gleichmäßige Stetigkeit von F, ein schwerer Satz (Wiener) ist nicht nötig.

Der Handbeweis setzt für k ≤ 1 einen Ansteckungsverlauf von beschränkter Variation voraus, Lean nur Messbarkeit. Der neue Weg braucht die stärkere Voraussetzung nicht.

## 7. Grenzen

- Geprüft sind Aussagen und Beweiswege, kein Lean-Beweis. Die Beweisdateien, die auf dem Zweig zu A schon liegen, habe ich nicht gelesen.
- Übernimmt ein Verfasser Beweise aus `code/` oder die Zusatzwege aus Abschnitt 6 (Formeln für N′ und u), muss sie eine andere Sitzung prüfen.
- Ob die Sätze neu sind, war nicht Teil des Auftrags.

## 8. Nachrechnen

- Lean 4.37.1, Mathlib v4.37.1. In `lean/` beide `Statement.lean` ablegen, dann `lake env lean SpreadCheck.lean` und `lake env lean GammaCheck.lean` (Endung `.txt` entfernen). `SpreadCheckVorPastFits.lean.txt` übersetzt nur mit der ersten Fassung (Commit `904cbdb`), das ist Absicht.
- `python least.py`, `python wave.py`; `gcc -Ofast -shared -fPIC -o gsim.so gsim.c -lm`, dann `python gsim.py ./gsim.so` (numpy, scipy, mpmath). Ausgaben in den gleichnamigen `.txt`-Dateien.
