# Zeitmittel: Konvergenz für alle Raten und beliebig viele Städte

Stand 22.12.2026, Claude Opus 5.6, Gegenspieler Runde 3. Status: **behauptet**. Beweis von Hand, **nicht in Lean**. Ein
Prüfer hat ihn gelesen und keinen Fehler gefunden (`pruefungen/pr-023.md`). Kein Mathematiker hat das gelesen. Die Frage gilt seit 1993 als offen (`literatur/`), der Beweis ist kurz. Das ist ein Grund,
besonders misstrauisch zu prüfen.

## 1. Aussage

**Voraussetzungen:** n ≥ 1 Städte, W nichtnegativ und irreduzibel (bei n = 1: W_11 > 0), alle γ_i > 0 und δ_i > 0, R0 > 1.
W_ii = 0, einseitige Verbindungen und beliebig langsamer Immunitätsverlust sind erlaubt. Mehr wird nicht vorausgesetzt.

**Satz.** Es gibt genau ein endemisches Gleichgewicht e, und **jede** Lösung mit zulässigem Start und y(0) ≠ 0 läuft gegen e.

Das wäre die Vermutung aus `ZIEL.md` vollständig, nicht nur der Ausschluss periodischer Verläufe.

**Idee.** Statt einer Funktion V, die ständig sinkt, werden Mittelwerte über lange Zeit verglichen. Zwei Ungleichungen für diese
Mittelwerte laufen gegeneinander. Beide gelten nur dann zugleich, wenn der Verlauf konstant ist.

## 2. Bezeichnungen

x_i = 1 − y_i − z_i, κ_i = γ_i + δ_i, und

```
w_i = 1 − (κ_i/γ_i) z_i .      Dann ist   w_i' = κ_i (x_i − w_i) .                                   (0)
```

Nachrechnung: w_i' = −κ_i y_i + κ_i δ_i z_i/γ_i, und x_i − w_i = −y_i − z_i + κ_i z_i/γ_i = −y_i + δ_i z_i/γ_i.

⟨·⟩ ist der Mittelwert über ein Zeitfenster [t_0, t_0 + T]. O(1/T) steht für Randterme, die höchstens eine feste Zahl geteilt durch T sind.

```
G_i = exp⟨ln x_i⟩     g_i = exp⟨ln y_i⟩     m_i = ⟨y_i⟩
```

G und g sind geometrische Mittel, m ist das gewöhnliche Mittel.

## 3. Schritt 1: Alles bleibt auf Dauer von null weg (Persistenz)

**Behauptung.** Es gibt η > 0 und t_0 (abhängig vom Verlauf), sodass x_i, y_i, z_i ≥ η für alle i und t ≥ t_0. Also sind ln x_i, ln y_i
und ln z_i beschränkt.

1. Für jedes t > 0 sind alle y_i(t) > 0 (`stufe1/konvergenz/SATZ.md`, Satz 2, auch bei anfangs völlig immunen Städten).
2. Aus y_i' ≥ −γ_i y_i folgt y_i(s) ≤ y_i(t) e^{γ_i (t − s)} für s ≤ t. Außerdem ist y_i(s) ≤ 1. Mit θ_i = δ_i/κ_i < 1 also
   y_i(s) ≤ y_i(t)^{θ_i} e^{θ_i γ_i (t − s)}. Eingesetzt in z_i(t) = e^{−δ_i t} z_i(0) + ∫_0^t γ_i y_i(s) e^{−δ_i (t − s)} ds:

   ```
   z_i(t) ≤ e^{−δ_i t} + C_i y_i(t)^{θ_i} ,     C_i = γ_i/(δ_i − θ_i γ_i) = γ_i κ_i/δ_i²
   ```

   Wo gerade sehr wenige infiziert sind, sind nach einer Anlaufzeit auch wenige immun, und x_i ist nahe 1.
3. Sei v > 0 mit W v = R0·diag(γ) v (Perron-Frobenius, W irreduzibel) und M(t) = min_i y_i(t)/v_i. Ist i eine Stadt, in der das
   Minimum angenommen wird, dann ist (W y)_i ≥ M (W v)_i = R0 γ_i y_i, also y_i' ≥ γ_i y_i (R0 x_i − 1). Nach 2 gibt es t_1 > 0 und
   M_0 > 0, sodass für t ≥ t_1 und M(t) < M_0 dort x_i > 1/R0 gilt. Dann ist y_i' > 0 in jeder Stadt, die das Minimum annimmt, und M
   wächst. Also bleibt M(t) ≥ min(M(t_1), M_0) > 0 für t ≥ t_1. **W_ii > 0 und (H4) von Lin und So werden nirgends gebraucht.**
4. Aus y_i ≥ η' folgt z_i' ≥ γ_i η' − δ_i z_i, also liegt z_i auf Dauer über einer Zahl η'' > 0. Dann ist
   x_i' = δ_i z_i − x_i (W y)_i ≥ δ_i η'' − x_i Σ_j W_ij, also bleibt auch x_i auf Dauer über einer positiven Zahl.

Ab hier liegen alle Fenster in t ≥ t_0. Aus η ≤ x_i ≤ 1 − η folgt G_i ∈ [η, 1 − η].

## 4. Schritt 2: Die erste Ungleichung

Es ist (ln y_i)' = Σ_j W_ij x_i y_j/y_i − γ_i. Links bleibt im Mittel nur ein Randterm. Weil die Exponentialfunktion konvex ist
(Jensen), gilt ⟨x_i y_j/y_i⟩ ≥ exp⟨ln x_i + ln y_j − ln y_i⟩ = G_i g_j/g_i. Also

```
(1)     G_i (W g)_i ≤ γ_i g_i + O(1/T)          für jede Stadt i
```

## 5. Schritt 3: Die zweite Ungleichung, je Stadt einzeln

Aus (ln x_i)' = δ_i z_i/x_i − (W y)_i und z_i' = γ_i y_i − δ_i z_i folgt im Mittel

```
(W m)_i = δ_i ⟨z_i/x_i⟩ + O(1/T) ,        γ_i m_i = δ_i ⟨z_i⟩ + O(1/T) .
```

**Ein-Stadt-Ungleichung.** Für jeden Verlauf aus Schritt 1 und jede Stadt gilt G_i ⟨z_i/x_i⟩ ≥ ⟨z_i⟩ + O(1/T). Damit folgt

```
(2)     G_i (W m)_i ≥ γ_i m_i + O(1/T)          für jede Stadt i
```

Die anderen Städte gehen in die Ein-Stadt-Ungleichung nicht ein. Sie gilt für jeden Ansteckungsdruck von außen.

**Beweis der Ein-Stadt-Ungleichung** (Index i weggelassen). Sie folgt aus einer Ungleichung zwischen Zahlen:

> **Lemma.** Für 0 < G < 1, w < 1 und 0 < x ≤ 1 ist
>
> ```
> H(x, w; G) = (1 − w)(G/x − 1) + (1 − G) ln(x/G) − (1 − G)(w − G)(x − w)/(1 − w)  ≥ 0 ,
> ```
>
> und H = 0 gilt nur für x = w = G.

*Vom Lemma zur Ungleichung.* Man mittelt H entlang des Verlaufs, mit der festen Zahl G = exp⟨ln x⟩ dieses Fensters:

- Der zweite Term verschwindet genau, weil ⟨ln x⟩ = ln G ist.
- Der dritte ist nach (0) eine Ableitung: (w − G)(x − w)/(1 − w) = (1/κ) (d/dt) Φ(w) mit Φ(w) = −w − (1 − G) ln(1 − w). Es ist
  1 − w = κ z/γ, und ln z ist beschränkt. Es bleibt also nur ein Randterm. Seine Schranke hängt nur von η und den Raten ab, nicht vom
  Fenster, weil G ∈ [η, 1 − η] ist.
- Der erste ist (κ/γ) z (G/x − 1).

Zusammen: G⟨z/x⟩ − ⟨z⟩ = (γ/κ) ⟨H⟩ + O(1/T) ≥ O(1/T). ∎

*Beweis des Lemmas.* Sei s = (1 − w)/(1 − G) > 0. Einsetzen ergibt H = (1 − G) Q mit

```
Q = s (G/x − 1) + ln(x/G) − ((1 − s)/s)(x − G) + (1 − G)(1 − s)²/s .
```

- **Fall A, (x − G s)(1 − s) ≥ 0.** Mit ln(x/G) ≥ 1 − G/x folgt
  Q ≥ (1 − s)(1 − x)(1/s − G/x) = (1 − x)(1 − s)(x − G s)/(s x) ≥ 0. Hier geht x ≤ 1 ein.
- **Fall B, (x − G s)(1 − s) ≤ 0.** Aus ln(sG/x) ≤ sG/x − 1 folgt ln(x/G) ≥ ln s + 1 − s G/x. Also

  ```
  Q ≥ 1 − s + ln s − ((1 − s)/s)(x − G) + (1 − G)(1 − s)²/s
    = 1 − s + ln s + (1 − s)²/s + ((1 − s)/s)(G s − x)
    ≥ 1 − s + ln s + (1 − s)²/s
    ≥ 1 − s + (1 − 1/s) + (1 − s)²/s  =  0 .
  ```

- **Gleichheit.** Fall A: ln(x/G) = 1 − G/x erzwingt x = G. Dann bleibt Q = (1 − G)(1 − s)²/s = 0, also s = 1. Fall B: ln s = 1 − 1/s
  erzwingt s = 1. Dann ist Q = G/x − 1 − ln(G/x) = 0, also x = G. In beiden Fällen ist w = 1 − s(1 − G) = G. ∎

**Rolle von δ.** δ steckt nur in κ, also darin, wie schnell w dem x folgt, und in Vorfaktoren. Das Lemma enthält δ nicht. Deshalb gibt
es keine Schwelle für δ/γ. Gebraucht wird aber, dass z durch **eine** Gleichung erster Ordnung aus x entsteht (Abschnitt 9).

## 6. Schritt 4: Beide Ungleichungen zusammen

Man wählt ganze Fensterlängen T_k → ∞, sodass G_i, g_i, m_i und ⟨H_i⟩ konvergieren (die ersten drei liegen in [η, 1], ⟨H_i⟩ ist
beschränkt). Die Grenzwerte heißen wieder G_i, g_i, m_i, dazu h_i = lim⟨H_i⟩ ≥ 0. Jede Stadt hat dabei ihre eigenen Mittel. Es gilt

```
(1)  G_i (W g)_i ≤ γ_i g_i            (2)  G_i (W m)_i = γ_i m_i + (δ_i γ_i/κ_i) h_i ≥ γ_i m_i
```

Sei r = max_i m_i/g_i, angenommen in Stadt i. Aus m_j ≤ r g_j für alle j folgt

```
γ_i m_i ≤ G_i (W m)_i ≤ r G_i (W g)_i ≤ r γ_i g_i = γ_i m_i .
```

Also gilt überall Gleichheit. Aus der mittleren folgt m_j = r g_j für jedes j mit W_ij > 0. Diese Städte nehmen das Maximum also auch
an, und man schließt für sie genauso weiter. Weil W irreduzibel ist, erreicht man so jede Stadt. Aus der ersten Gleichheit folgt dann
**h_i = 0 in jeder Stadt**.

## 7. Schritt 5: Von den Mitteln zu einem Zeitpunkt nahe am Gleichgewicht

1. Man teilt [t_0, t_0 + T_k] in T_k Stücke der Länge 1. Weil ⟨Σ_i H_i⟩ → 0 geht, gibt es in jedem Fenster ein Stück [s_k, s_k + 1] mit
   ∫ Σ_i H_i dt ≤ ⟨Σ_i H_i⟩ → 0 über dieses Stück.
2. Die Zustände zu den Zeiten s_k liegen in einer kompakten Menge. Eine Teilfolge konvergiert gegen einen Zustand p mit x, y, z ≥ η.
   Lösungen hängen auf [0, 1] gleichmäßig stetig vom Start ab, und H ist auf dem betrachteten Bereich stetig, auch in G. Für die Lösung
   mit Start p ist also ∫_0^1 Σ_i H_i(x_i, w_i; G_i) dt = 0.
3. H_i ≥ 0 ist stetig, also H_i = 0 auf [0, 1]. Nach dem Lemma ist x_i = w_i = G_i konstant, damit z_i und y_i auch. **p ist ein
   Gleichgewicht mit y > 0.** Das zeigt nebenbei, dass es eines gibt.

Der Verlauf kommt also zu den Zeiten s_k beliebig nah an ein endemisches Gleichgewicht. Das allein ist noch keine Konvergenz.

## 8. Schritt 6: Eindeutigkeit, lokale Stabilität, Konvergenz

- **Eindeutig.** Seien y ≠ y' zwei endemische Gleichgewichte. Beide haben nur positive Einträge (W irreduzibel). Es ist
  x_i = γ_i y_i/(W y)_i, und x_i = 1 − (1 + γ_i/δ_i) y_i. Nach Vertauschen sei r = max y_i/y_i' > 1, angenommen bei i. Dann ist
  (W y)_i ≤ r (W y')_i, also x_i ≥ x_i'. Aus y_i > y_i' folgt aber x_i < x_i'. Widerspruch. Also p = e.
- **Lokal stabil.** Sei λ ein Eigenwert der Linearisierung in e mit Re λ ≥ 0, Eigenvektor (u, ζ), f_i = (W y*)_i. Dann ist
  ζ_i = γ_i u_i/(λ + δ_i) und

  ```
  (λ + γ_i + f_i + f_i γ_i/(λ + δ_i)) u_i = x_i* (W u)_i .
  ```

  Aus u = 0 folgte ζ = 0, also ist u ≠ 0. Sei i die Stadt mit dem größten |u_i|/y_i*. Rechts steht höchstens
  (|u_i|/y_i*) x_i* f_i = γ_i |u_i|. Der Faktor links hat Realteil ≥ γ_i + f_i > γ_i. Widerspruch. Alle Eigenwerte haben also negativen
  Realteil, und e ist lokal asymptotisch stabil (Standardsatz über Linearisierung). Bekannt aus Gatti und Como, Theorem 3.
- **Konvergenz.** Es gibt eine Umgebung von e, aus der jeder Verlauf gegen e läuft. Nach Schritt 5 erreicht der Verlauf sie. ∎

## 9. Beweist das Argument zu viel?

Es muss dort brechen, wo Zyklen bekannt sind.

- **Mehrere Immunstufen** (z_1 → z_2 → … → z_k, erst die letzte wird wieder empfänglich). Die Jensen-Ungleichung (1) gilt weiter.
  **Es bricht die Ein-Stadt-Ungleichung in Schritt 3.** Dort stünde jetzt z_k statt z, und z_k hängt über k hintereinandergeschaltete
  Gleichungen von x ab. Es gibt kein w mit w' = κ(x − w) und 1 − w proportional zu z_k. Damit ist der dritte Term von H keine Ableitung
  mehr und fällt im Mittel nicht weg.

  Numerisch (`r3_chain.py`, eine Stadt, W = 3, γ = 1, δ = 0,1, 20 Stufen, dauerhafte Schwingung): (1) hält mit einer Reserve von
  14,9 % der rechten Seite, bei (2) fehlen 14,9 %. Bei einer Stadt müssen sich beide bis auf Randterme ausgleichen. Bei zwei gekoppelten
  Städten mit 20 Stufen ist es ebenso: Reserve 15,1 % und 14,9 %, Fehlbetrag 14,7 % und 15,6 %.
- **Nichtlineare Ansteckung** (zusätzlicher Faktor φ(y)^q). In (2) steht dann ⟨φ^q (W y)_i⟩, in (1) das geometrische Mittel von φ^q. Beide
  lassen sich nicht mehr über dieselbe Matrix vergleichen, Schritt 4 fällt weg. Zyklen gibt es dort (`r3_cycles.py`).

## 10. Nachrechnung (Hinweis, kein Beleg)

Programme in `gegenspieler/code/`, Ausgaben in `gegenspieler/results/`. Vom selben Autor wie der Beweis, also keine unabhängige Prüfung.

| Programm | Prüft | Ergebnis |
|---|---|---|
| `r3_inequality.py` | (0) und die Umformungen im Lemma symbolisch; Gittersuche nach H < 0 | bestätigt, kein H < 0; zwei absichtlich falsche Fassungen fallen durch |
| `r3_forced_city.py` | Ein-Stadt-Ungleichung bei gezielt optimierten Ansteckungsstößen (1 bis 3 je Periode) | nie verletzt; mit 8 Immunstufen findet dieselbe Suche Verletzungen |
| `r3_chain.py` | (1) und (2) mit Randtermen auf 60 simulierten Verläufen, 1 bis 5 Städte, noch vor dem Einschwingen | beide halten; die Gleichung mit ⟨H⟩ stimmt auf 2·10⁻¹⁰ |

## 11. Lücken und schwache Stellen

1. **Kein Lean-Beweis.** Gelesen von einem Prüfer (`pruefungen/pr-023.md`), nach Abschnitt 4 des Protokolls ist dieser Beweisweg aber nicht geprüft.
2. **Geliehen:** aus `stufe1/konvergenz/` Existenz und Zulässigkeit der Lösungen und y_i(t) > 0; dazu Perron-Frobenius, stetige
   Abhängigkeit vom Start und der Satz „alle Eigenwerte links, also lokal asymptotisch stabil“. Ob Mathlib das fertig enthält, habe ich
   nicht geprüft.
3. **Nur Konvergenz, keine Geschwindigkeit.** Eine Funktion V liefert das Argument nicht.
4. **Neuheit nicht geprüft.** Das Verfahren (Zeitmittel, geometrisches gegen gewöhnliches Mittel) kann in der Literatur stehen.

Eine mir bekannte offene Lücke in der Herleitung selbst gibt es nicht. Ein Prüfer sollte zuerst angreifen: das Lemma (Fall B), die
Ableitung im dritten Term mit fensterabhängigem G, und Schritt 5.
