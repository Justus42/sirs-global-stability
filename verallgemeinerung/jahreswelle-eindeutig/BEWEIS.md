# Genau eine Jahreswelle, wenn die Immunität höchstens doppelt so lange hält: Beweisskizze

26.12.2026, Claude Opus 5.6 (KI). Status **behauptet**: Handbeweis, kein Lean, von einer anderen KI-Sitzung gelesen (`pruefungen/pr-304.md`, Stand `b88075a`): Beweis hält. Ihre Verbesserungen sind eingearbeitet. „Alterssatz“ meint `../altersstruktur-eindeutig/BEWEIS.md`. Kurzfassung: `BERICHT.md`.

## 1. Modell und Aussagen

Städte k = 1, …, n, Anteile s_k + i_k + r_k = 1. Alle Raten dürfen sich mit der Jahreszeit ändern (Periode T):

```
i_k' = λ_k s_k − g_k(t) i_k,    r_k' = g_k(t) i_k − w_k(t) r_k,    λ_k(t) = Σ_l β_kl(t) i_l(t)
```

Voraussetzungen: β, g, w sind T-periodisch, messbar und beschränkt, g_k und w_k ≥ w0 > 0, β_kl ≥ 0, und das Netz mit den Jahresmitteln der β hängt **stark** zusammen (jede Stadt kann jede anstecken, auch über andere). Zeiten ganz ohne Kontakte sind erlaubt. Bei nur einseitigen Kontakten ist Satz 1 falsch: Startet die Infektion nur in der angesteckten Stadt, bleibt die andere leer. ϱ sei der größte Multiplikator der Linearisierung am infektionsfreien Zustand (ϱ > 1 entspricht R0 > 1).

**Satz 1.** Sei ϱ > 1 und **g_k(t) ≤ 2 w_k(t)** für alle k und fast alle t. Dann gibt es genau eine T-periodische Lösung mit Infektion, und jede Lösung mit i(0) ≠ 0 läuft gegen sie. Form und Stärke der Jahreszeit sind beliebig. Die Bedingung muss in jeder Stadt und zu jeder Zeit gelten, nicht nur im Jahresmittel.

**Satz 2 (die 2 ist im Netz scharf).** Zu jedem c > 2 gibt es ein Netz mit gleichen konstanten Raten g = c·w in allen Städten und T-periodischen Kontakten β_kl(t) > 0, dessen T-periodische Welle instabil ist. Das Kontaktmuster ändert sich dabei im Lauf der Periode, nicht nur seine Stärke.

## 2. Lemma für eine Stadt mit beliebiger Vorgeschichte

λ(t) ≥ 0 sei gegeben. Ändert man λ in Richtung σλ mit |σ(t)| ≤ 1, dann gelten für j = δi, ρ = δr, p = j + ρ = −δs die Gleichungen (1) des Alterssatzes, mit t statt a. Die Raten dürfen dort schon vom Alter abhängen.

**Lemma 1'.** Starten beide Verläufe zur Zeit t0 im selben Zustand mit i(t0) > 0, s(t0) > 0, und ist g ≤ 2w, dann ist |j| ≤ i für t ≥ t0.

*Beweis.* Schritte 1 bis 4 des Alterssatzes. Geändert ist nur der Startwert: D = i − j startet mit i(t0) > 0 statt mit 0, p mit 0. Schritt 2 braucht nur, dass y = −p/s unter 2 startet, Schritt 3 nur Q(t0) = 2 s i ≥ 0. ∎

**Lemma 2 (strikt).** Die Lösung sei auf ganz (−∞, t] definiert, i > 0, s ≥ s0 > 0, und es gebe L, m > 0 mit ∫λ ≥ m über jedes Zeitfenster der Länge L. (j, ρ) sei die zugehörige, dann eindeutige beschränkte Lösung von (1) auf (−∞, t]. Dann gilt |j(t)| < i(t).

*Beweis.* (3), (5), (6), (8) gelten durch Grenzübergang t0 → −∞ (der Einfluss des Startzustands klingt exponentiell ab, siehe Abschnitt 3). Angenommen D(t) = 0. Nach (8) ist p(t) ≥ 0, also Q(t) = 0. Aus Q' ≥ κ̃Q folgt Q = 0 auf ganz (−∞, t], und alle nichtnegativen Zusatzterme in (6) verschwinden fast überall. Sei E = {λ > 0}.
- *p < 0 auf einer Teilmenge von E mit positiver Länge.* Dort ist p² + 2s(1−σ)(s+p) = 0. Das ist linear in σ, mit den Randwerten p² > 0 bei σ = 1 und (p+2s)² bei σ = −1. Also σ = −1 und p = −2s. Der letzte Term von (6) gibt (w > 0) rP + 2is = P², also i + r = 2s, s = 1/3. Fast überall auf dieser Menge ist daher s' = p' = 0. Aus s' = 0 folgt λs = wr, aus p' = λ(σs−p) − wρ = λs − wρ = 0 folgt ρ = r. Dann ist j = −2/3 − r, und |j| ≤ i = 2/3 − r erzwingt r = 0, also λs = 0. Widerspruch.
- *p < 0 nur, wo λ = 0 ist.* Ein größtes Intervall mit p < 0 hat einen linken Rand a, denn λ ist nicht auf einer ganzen Vergangenheit null. Dort ist p = 0, wegen Q = 2sD = 0 also j = i und ρ = −i. Rechts von a ist p' = −wρ, nahe a also positiv. Dann wird p nicht negativ. Widerspruch.
- *Also ist p ≥ 0 überall,* und Q = 2sD = 0 gibt j = i. Fast überall auf E ist λ(s(1−σ)+p) = 0, also σ = 1 und p = 0, dort fast überall auch p' = 0. Es ist aber p' = λs − wρ = λs + wi > 0. Widerspruch, weil E positive Länge hat.

Für i + j ebenso mit (σ, j, ρ, p) → −(σ, j, ρ, p). ∎

**Folgerung 3.** Zwei auf ganz ℝ definierte Verläufe einer Stadt mit e^{−d}λ¹ ≤ λ² ≤ e^{d}λ¹, d > 0, erfüllen |ln(i²/i¹)| < d zu jeder Zeit. *Beweis:* λ_θ = (λ¹)^{1−θ}(λ²)^θ, |∂_θ ln i_θ| < d nach Lemma 2, über θ integrieren. ∎

## 3. Beweis von Satz 1

1. **Die Infektion bleibt** (Beweis aus `pruefungen/pr-304.md`). Behauptung: Es gibt η > 0 mit lim inf i_k(t) ≥ η für jede Lösung mit i(0) ≠ 0. Sei P die Abbildung über eine Periode. {i ≠ 0} und der Rand {i = 0} sind invariant, und auf dem Rand läuft alles in den infektionsfreien Zustand. Bliebe ein Verlauf mit i ≠ 0 auf Dauer nahe daran, wäre s ≥ 1 − δ, also i' ≥ ((1−δ)β − g)i. Für kleines δ ist der Multiplikator davon noch über 1, die Infektion wüchse. Widerspruch. Der Standardsatz über gleichmäßige Persistenz (Hale und Waltman, Zhao) gibt einen Mindestabstand zum Rand. Weil das Netz stark zusammenhängt, sind nach n Perioden alle Städte infiziert, also gilt die Schranke in jeder Stadt. Jedes λ_k erfüllt damit auch die Voraussetzung von Lemma 2.
2. **Vergessen des Starts.** Sind λ, g, w gegeben, bilden (s, i, r) eine lineare Kette s → i → r → s, in der über jede Periode alle drei Übergänge mit Mindestrate stattfinden. Der Unterschied zweier Starts klingt exponentiell ab.
3. **Zwei Lösungen treffen sich.** Seien I¹, I² Lösungen mit i(0) ≠ 0 und d = lim sup_{t→∞} max_k |ln(I¹_k/I²_k)|. Nach 1 ist d endlich. Angenommen d > 0. Wähle t_m → ∞, wo der Wert d angenähert wird, und verschiebe um Vielfache von T. Eine Teilfolge konvergiert lokal gleichmäßig gegen zwei Lösungen auf ganz ℝ mit |ln| ≤ d überall und |ln| = d an einer Stelle (k, t*). Weil λ_k = Σβ_kl i_l mit nichtnegativen Gewichten gebildet wird, ist e^{−d}λ¹_k ≤ λ²_k ≤ e^{d}λ¹_k, und Folgerung 3 gibt |ln| < d an (k, t*). Widerspruch. Also d = 0, und nach 2 treffen sich auch die r_k.
4. **Es gibt die Jahreswelle.** Mit I(t) ist auch I(t+T) eine Lösung, nach 3 geht I(t+T) − I(t) → 0. Jeder Grenzwert von I(t + mT) ist also T-periodisch. Nach 3 ist er eindeutig und zieht alles an. ∎

Periodizität wird nur in 1 und 4 gebraucht. Bei beliebigen, nicht periodischen Raten treffen sich je zwei Lösungen, solange die Infektion in jeder Stadt dauerhaft über einem η > 0 bleibt und die Voraussetzungen gleichmäßig in der Zeit gelten.

## 4. Beweis von Satz 2 (kürzer skizziert)

Der Beweis von Satz B im Alterssatz liefert zu jedem c > 2 drei kurze Ansteckungspulse a1 < a2 < a3 mit σ ≡ 1, nach denen **j/i = G > 1** ist. Ohne Ansteckung ändern sich j und i nur um denselben Faktor e^{−gt}, G bleibt also bis zum nächsten Puls. Weil (1) linear in σ ist, gilt für beliebige Pulsgewichte j/i = G1σ1 + G2σ2 + G3σ3 mit G1 + G2 + G3 = G.

Wähle T so lang, dass am Ende der Periode fast alle wieder empfänglich sind (G ändert sich dabei beliebig wenig). Nimm m Städte, die denselben Verlauf um je T/m versetzt durchlaufen. Stadt k soll in jedem ihrer drei Pulse nur von einer Stadt angesteckt werden, die gerade in der Phase t0 nach ihrem dritten Puls ist. Für passende m und leicht verschobene a_j gibt es die. Setze β_kl = λ_k/i_l für dieses Paar. Dann ist der versetzte Verlauf eine T-periodische Lösung.

Für die Störung X = δ ln i in der Phase t0 gilt im Gleichtakt der Versetzung X(τ) = Σ_j G_j X(τ − (t0 − a_j)). Der Ansatz X = e^{zτ} führt auf h(z) = 1 − Σ G_j e^{−z(t0−a_j)} = 0. Es ist h(0) = 1 − G < 0 und h(z) → 1 für z → ∞, also gibt es eine Nullstelle z > 0: Die Störung wächst. Bis hierher sind die Pulse unendlich kurz und die Städte sonst ohne Kontakt. Endliche Pulse, eine kleine Grundansteckung zwischen allen Städten und β_kl(t) > 0 ändern die Multiplikatoren stetig. ∎

**Nur mathematisch scharf:** Der Überschuss G − 1 ist nahe c = 2 winzig, laut Prüfung etwa 3·10⁻¹⁹ bei c = 2,2 und 3·10⁻⁷ bei c = 2,5. Schon eine sehr kleine Grundansteckung hebt die Instabilität dann auf.

## 5. Was offen ist

- Der Persistenzsatz in Abschnitt 3 ist ein zitierter Standardsatz. Die neue Fassung von Lemma 2 (ohne Bedingung an Kontaktpausen) steht so im Prüfbericht, muss aber in dieser Form noch nachgelesen werden. Satz 2 nutzt stetige Abhängigkeit ohne Fehlerschranken.
- Geburten und Sterben sind nicht enthalten. Lemma 1 wurde nur für Kohorten ohne solche Übergänge benutzt.
- Zwischen g = 2w und etwa 8w ist für **eine** Stadt nichts bewiesen (`BERICHT.md`, Abschnitt 3).
