# Genau eine Jahreswelle, wenn die Immunität höchstens doppelt so lange hält: Beweisskizze

26.12.2026, Claude Opus 5.6 (KI). Status **behauptet**: Handbeweis, kein Lean, noch von keiner anderen Sitzung gelesen. „Alterssatz“ meint `../altersstruktur-eindeutig/BEWEIS.md`. Kurzfassung: `BERICHT.md`.

## 1. Modell und Aussagen

Städte k = 1, …, n, Anteile s_k + i_k + r_k = 1. Alle Raten dürfen sich mit der Jahreszeit ändern (Periode T):

```
i_k' = λ_k s_k − g_k(t) i_k,    r_k' = g_k(t) i_k − w_k(t) r_k,    λ_k(t) = Σ_l β_kl(t) i_l(t)
```

Voraussetzungen: β, g, w sind T-periodisch, messbar und beschränkt, g_k und w_k ≥ w0 > 0, β_kl ≥ 0, Σ_l β_kl(t) > 0 für fast alle t, und das Netz mit den Jahresmitteln der β hängt zusammen. ϱ sei der größte Multiplikator der Linearisierung am infektionsfreien Zustand (ϱ > 1 entspricht R0 > 1).

**Satz 1.** Sei ϱ > 1 und **g_k(t) ≤ 2 w_k(t)** für alle k und fast alle t. Dann gibt es genau eine T-periodische Lösung mit Infektion, und jede Lösung mit i(0) ≠ 0 läuft gegen sie. Form und Stärke der Jahreszeit sind beliebig.

**Satz 2 (die 2 ist im Netz scharf).** Zu jedem c > 2 gibt es ein Netz mit gleichen konstanten Raten g = c·w in allen Städten und T-periodischen Kontakten β_kl(t) > 0, dessen T-periodische Welle instabil ist. Das Kontaktmuster ändert sich dabei im Lauf der Periode, nicht nur seine Stärke.

## 2. Lemma für eine Stadt mit beliebiger Vorgeschichte

λ(t) ≥ 0 sei gegeben. Ändert man λ in Richtung σλ mit |σ(t)| ≤ 1, dann gelten für j = δi, ρ = δr, p = j + ρ = −δs die Gleichungen (1) des Alterssatzes, mit t statt a. Die Raten dürfen dort schon vom Alter abhängen.

**Lemma 1'.** Starten beide Verläufe zur Zeit t0 im selben Zustand mit i(t0) > 0, s(t0) > 0, und ist g ≤ 2w, dann ist |j| ≤ i für t ≥ t0.

*Beweis.* Schritte 1 bis 4 des Alterssatzes. Geändert ist nur der Startwert: D = i − j startet mit i(t0) > 0 statt mit 0, p mit 0. Schritt 2 braucht nur, dass y = −p/s unter 2 startet, Schritt 3 nur Q(t0) = 2 s i ≥ 0. ∎

**Lemma 2 (strikt).** Ist die Lösung auf ganz (−∞, t] definiert, i > 0, s ≥ s0 > 0, λ > 0 fast überall, und ist (j, ρ) die zugehörige beschränkte Lösung von (1) auf (−∞, t], dann gilt |j(t)| < i(t).

*Beweis.* (3), (5), (6), (8) gelten durch Grenzübergang t0 → −∞ (der Einfluss des Startzustands klingt exponentiell ab, siehe Abschnitt 3). Angenommen D(t) = 0. Nach (8) ist p(t) ≥ 0, also Q(t) = 0. Aus Q' ≥ κ̃Q folgt Q = 0 auf ganz (−∞, t], und alle nichtnegativen Zusatzterme in (6) verschwinden fast überall.
- *Wo p < 0 ist* (offene Menge): λ > 0 gibt p² + 2s(1−σ)(s+p) = 0. Das ist linear in σ, mit den Randwerten p² > 0 bei σ = 1 und (p+2s)² bei σ = −1. Also σ = −1 und p = −2s. Der letzte Term von (6) gibt (w > 0) rP + 2is = P², also i + r = 2s, s = 1/3, dort konstant. Aus s' = 0 folgt λs = wr, aus p' = λ(σs−p) − wρ = λs − wρ = 0 folgt ρ = r. Dann ist j = −2/3 − r und |j| ≤ i = 2/3 − r erzwingt r = 0, also λs = 0. Widerspruch.
- *Also ist p ≥ 0 überall.* Q = 2sD = 0 gibt j = i, und λ(s(1−σ)+p) = 0 gibt p = 0, also ρ = −i. Aus ρ' = gj − wρ wird i' = −(g+w)i. Rückwärts in der Zeit wächst i dann unbeschränkt. Widerspruch zu i ≤ 1.

Für i + j ebenso mit (σ, j, ρ, p) → −(σ, j, ρ, p). ∎

**Folgerung 3.** Zwei auf ganz ℝ definierte Verläufe einer Stadt mit e^{−d}λ¹ ≤ λ² ≤ e^{d}λ¹, d > 0, erfüllen |ln(i²/i¹)| < d zu jeder Zeit. *Beweis:* λ_θ = (λ¹)^{1−θ}(λ²)^θ, |∂_θ ln i_θ| < d nach Lemma 2, über θ integrieren. ∎

## 3. Beweis von Satz 1

1. **Die Infektion bleibt.** Bei ϱ > 1 gibt es η > 0 mit lim inf i_k(t) ≥ η für jede Lösung mit i(0) ≠ 0. Das ist die bekannte gleichmäßige Persistenz periodischer Epidemiemodelle (Schwelle nach Wang und Zhao 2008, hier **nicht nachgelesen**; im Netz mit Schutzverlust ist der infektionsfreie Zustand der einzige Randzustand).
2. **Vergessen des Starts.** Sind λ, g, w gegeben, bilden (s, i, r) eine lineare Kette s → i → r → s, in der über jede Periode alle drei Übergänge mit Mindestrate stattfinden. Der Unterschied zweier Starts klingt exponentiell ab.
3. **Zwei Lösungen treffen sich.** Seien I¹, I² Lösungen mit i(0) ≠ 0 und d = lim sup_{t→∞} max_k |ln(I¹_k/I²_k)|. Nach 1 ist d endlich. Angenommen d > 0. Wähle t_m → ∞, wo der Wert d angenähert wird, und verschiebe um Vielfache von T. Eine Teilfolge konvergiert lokal gleichmäßig gegen zwei Lösungen auf ganz ℝ mit |ln| ≤ d überall und |ln| = d an einer Stelle (k, t*). Weil λ_k = Σβ_kl i_l mit nichtnegativen Gewichten gebildet wird, ist e^{−d}λ¹_k ≤ λ²_k ≤ e^{d}λ¹_k, und Folgerung 3 gibt |ln| < d an (k, t*). Widerspruch. Also d = 0, und nach 2 treffen sich auch die r_k.
4. **Es gibt die Jahreswelle.** Mit I(t) ist auch I(t+T) eine Lösung, nach 3 geht I(t+T) − I(t) → 0. Jeder Grenzwert von I(t + mT) ist also T-periodisch. Nach 3 ist er eindeutig und zieht alles an. ∎

Periodizität wird nur in 1 und 4 gebraucht. Bei beliebigen, nicht periodischen Raten treffen sich je zwei Lösungen, solange die Infektion in jeder Stadt dauerhaft über einem η > 0 bleibt und die Voraussetzungen gleichmäßig in der Zeit gelten.

## 4. Beweis von Satz 2 (kürzer skizziert)

Der Beweis von Satz B im Alterssatz liefert zu jedem c > 2 drei kurze Ansteckungspulse a1 < a2 < a3 mit σ ≡ 1, nach denen **j/i = G > 1** ist. Ohne Ansteckung ändern sich j und i nur um denselben Faktor e^{−gt}, G bleibt also bis zum nächsten Puls. Weil (1) linear in σ ist, gilt für beliebige Pulsgewichte j/i = G1σ1 + G2σ2 + G3σ3 mit G1 + G2 + G3 = G.

Wähle T so lang, dass am Ende der Periode fast alle wieder empfänglich sind (G ändert sich dabei beliebig wenig). Nimm m Städte, die denselben Verlauf um je T/m versetzt durchlaufen. Stadt k soll in jedem ihrer drei Pulse nur von einer Stadt angesteckt werden, die gerade in der Phase t0 nach ihrem dritten Puls ist. Für passende m und leicht verschobene a_j gibt es die. Setze β_kl = λ_k/i_l für dieses Paar. Dann ist der versetzte Verlauf eine T-periodische Lösung.

Für die Störung X = δ ln i in der Phase t0 gilt im Gleichtakt der Versetzung X(τ) = Σ_j G_j X(τ − (t0 − a_j)). Der Ansatz X = e^{zτ} führt auf h(z) = 1 − Σ G_j e^{−z(t0−a_j)} = 0. Es ist h(0) = 1 − G < 0 und h(z) → 1 für z → ∞, also gibt es eine Nullstelle z > 0: Die Störung wächst. Endliche Pulse, eine kleine Grundansteckung zwischen allen Städten und β_kl(t) > 0 ändern die Multiplikatoren stetig. ∎

## 5. Was offen ist

- Lücken, die ein Prüfer ansehen sollte: Schritt 1 in Abschnitt 3 ist zitiert, nicht bewiesen. Satz 2 nutzt stetige Abhängigkeit ohne Fehlerschranken.
- Geburten und Sterben sind nicht enthalten. Lemma 1 wurde nur für Kohorten ohne solche Übergänge benutzt.
- Zwischen g = 2w und etwa 8w ist für **eine** Stadt nichts bewiesen (`BERICHT.md`, Abschnitt 3).
