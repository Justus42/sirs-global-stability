# Zwei Städte mit gekoppeltem Logarithmus

Stand 22.12.2026, Claude Opus 5.6. Satz 1 und Satz 2: geprüft nach Abschnitt 4 des Protokolls
(`pruefungen/pr-010.md`), Satz 3 mit Zusatz ebenso (`pruefungen/pr-019.md`). Alles andere: **behauptet**. Kein Mathematiker hat das gelesen. Lean: siehe Abschnitt 9.

**Antwort auf die Auftragsfrage:** Ja. Die Funktion von Gatti und Como lässt sich mit einer kleinen Änderung
der Gewichte auf W nicht vom Rang eins **und** γ_1 ≠ γ_2 erweitern. Ein Strafterm für y_1/y_2 ist nicht nötig.

## 1. Voraussetzungen und Bezeichnungen

Modell aus `ZIEL.md` mit n = 2, alle W_ij ≥ 0, W_12 > 0, W_21 > 0, alle γ_i, δ_i > 0. (x*, y*, z*) sei ein endemisches
Gleichgewicht. Alles Folgende lässt sich aus den Raten und dem Gleichgewicht ausrechnen (i, j = 1, 2):

```
N   = x_2* W_21 (y_1*)² + x_1* W_12 (y_2*)²
p_1 = x_2* W_21 y_1*/N,   p_2 = x_1* W_12 y_2*/N          also p_1 y_1* + p_2 y_2* = 1
I_i = W_i1 y_1* + W_i2 y_2* = γ_i y_i*/x_i*               Ansteckungsdruck im Gleichgewicht
b_ij = W_ij/p_j,   m_i = b_i1 − b_i2                      Abweichung vom Rang-eins-Fall
P_i = p_i x_i*,    k_i = δ_i (γ_i + δ_i)/γ_i
θ   = p_1 y_1*,    w_1 = 1 − θ,   w_2 = −θ
```

p ist der linke Eigenvektor zu diag(x*) W − diag(γ), also Σ_i P_i W_ij = γ_j p_j. Daraus folgt
P_1 m_1 + P_2 m_2 = γ_1 − γ_2.

**Achtung, W_11 > 0 und W_22 > 0:** Das Modell erlaubt W_ii = 0, die Bedingungen B0 und B aber nicht. B0 verlangt b_ij > 0 für alle
i, j. In B hat a_i² in der Form F_i den Faktor b_ii (η A_i + μ_i), der bei W_ii = 0 null ist, dann ist (B1) unerfüllbar.
Die Sätze bleiben dort richtig, sagen aber nichts. Das liegt am Beweisweg, nicht nachweislich an V.

Sind alle W_ij > 0, gilt m_1 = m_2 = 0 genau dann, wenn W Rang eins hat und γ_1 = γ_2 ist.

**Die Funktion.** Für Zahlen μ_1, μ_2 < 1 sei λ_i = 1 − μ_i und h(y) = p_1 y_1 + p_2 y_2, also h* = 1:

```
V = Σ_i λ_i p_i/(2 x_i*) [ (x_i − x_i*)² + (δ_i/γ_i)(z_i − z_i*)² ] + h − 1 − ln h
```

Für μ = 0, Rang eins und γ_1 = γ_2 ist das bis auf einen Faktor die Funktion von Gatti und Como.
Neu sind die Wahl von p außerhalb dieses Falls und die etwas kleineren Gewichte (μ > 0).

## 2. Satz 1: ausdrückliche Umgebung (Bedingung B0)

Sei κ = min über i von { I_i/2, k_i/(4 P_i) } und μ_i = κ/I_i. Gilt für alle i, j, l

```
18 |m_l| < κ     und     24 |m_l| P_i < b_ij ,
```

dann ist V' < 0 in **jedem** Zustand mit y_1, y_2 ≥ 0 und y ≠ 0 außer im Gleichgewicht.

Im bekannten Fall von Gatti und Como (Rang eins, alle W_ij > 0, γ_1 = γ_2) ist m = 0, und B0 gilt immer. B0 beschreibt also
eine Umgebung **aller** dieser Fälle. Sie ist klein: Bei Zufallsraten
verträgt sie im Median 0,6 % (moderate), 0,05 % (wide) und 0,01 % (slow) Abweichung der Raten (`b0_size.py`, Hinweis).

## 3. Satz 2: größere Bedingung B

(Nicht zu verwechseln mit der gleichnamigen Bedingung B der klassischen Bauform in `stufe1/klassisch/SATZ.md`.)

Gesucht sind drei Zahlen μ_1 < 1, μ_2 < 1 und 0 < η < 1. Sie sind frei wählbar, B prüft sie nach. Sei λ_i = 1 − μ_i,
A_i = λ_i/P_i, K_i = A_i k_i, σ = η/(1 − η), c = max(0, λ_2 m_2 − λ_1 m_1).

**(B1)** Für j = 1 und j = 2 ist diese quadratische Form in (a_1, a_2, ζ_1, ζ_2) positiv definit
(gleichwertig: die vier führenden Hauptminoren ihrer symmetrischen Matrix sind > 0), mit G = a_1 + a_2 + ζ_1 + ζ_2 und v = θ G − a_1 − ζ_1:

```
F_j = Σ_i [ η A_i b_ij a_i² + K_i ζ_i² + G (b_ij − λ_i I_i) a_i + v λ_i m_i a_i ]
```

**(B2)** Für j = 1, 2 und l = 1, 2 gilt, mit L_i = b_ij − λ_i I_i + σ λ_i (b_il − I_i) und
r_1 = θ − σ w_l, r_2 = 1 − θ + σ w_l:

```
Σ_i [ L_i r_i − L_i²/(4 K_i) ] > c σ² w_l²
```

Das sind zwölf Zahlen, die positiv sein müssen (acht Hauptminoren, vier Ungleichungen). Nachrechenbar ist B also zu **gegebenen**
μ_1, μ_2, η und gegebenem Gleichgewicht. Wie man die drei Zahlen aus den Raten bekommt, sagt der Satz nicht; hier werden sie
gesucht. Eine erfolglose Suche beweist nicht, dass es sie nicht gibt.

**Gilt B, dann ist V' < 0 in jedem Zustand mit y_1, y_2 ≥ 0 und y ≠ 0 außer im Gleichgewicht.**

## 4. Beispiele

| | W | γ | δ | x*, y*, z* (beide Städte) | μ_1 = μ_2, η |
|---|---|---|---|---|---|
| **E1** | [[1, 2], [3, 1]] | 3/2, 2 | 3/2, 2 | 1/2, 1/4, 1/4 | 1/4, 1/4 |
| **E2** | [[5, 5], [5, 24/5]] | 1, 49/50 | 1/89, 49/4450 | 1/10, 1/100, 89/100 | 1/50, 1/20 |

Beide erfüllen B, exakt mit Brüchen gerechnet.

In Lean kommt **E3** für B0 dazu: W = [[1, 101/100], [51/50, 1]], γ = δ = (201/200, 101/100), Gleichgewicht wie E1.

- **E1** liegt weit weg vom Rang eins (Determinante −5), hat γ_1 ≠ γ_2, und keine Stadt ist allein endemisch
  (W_ii < γ_i). Damit fällt es weder unter Gatti und Como noch unter Theorem 4.1 von Lin und So. Vorbehalt wie in
  `literatur/`: Yang u. a. 2017 ist nicht gelesen; laut Zweitquelle setzt die Arbeit ein ungerichtetes Netz voraus.
  Der gleichzeitig entstandene Satz in `stufe1/klassisch/` deckt E1 ebenfalls ab (dort gilt Q = (1/9, 1/8)), E2 nicht.
- **E2** zeigt, dass die Bauform mehr kann als die klassische: Für diese Raten gibt es **keine** Gewichte a, b, c ≥ 0
  der klassischen Bauform (exakter Nachweis mit vier Zuständen, `compare_classical.py`, Prüfcode aus `numerik/`).
- **Offene Menge:** B und B0 bestehen aus strengen Ungleichungen zwischen Ausdrücken, die stetig von (W, x*, y*)
  abhängen. Das Gleichgewicht hängt seinerseits stetig von (W, γ, δ) ab, weil es eindeutig und nicht entartet ist (Gatti und
  Como, Corollary 1 und Theorem 3). Um E1 und E2 gelten B und die Sätze also auf offenen Mengen von Raten. Nicht in Lean.

## 5. Beweis

**Schritt 1, Gleichung.** Mit a_i = p_i (x_i − x_i*), ζ_i = p_i (z_i − z_i*), G = 1 − h, w = p_1 y_1/h − θ und v = h w gilt

```
V' = − Σ_i [ A_i (W y)_i a_i² + K_i ζ_i² + G (μ_i I_i + w m_i) a_i + v λ_i m_i a_i ]          (1)
```

Gründe: Weil p linker Eigenvektor ist, gilt h' = Σ_i p_i (x_i − x_i*)(W y)_i. Das Gewicht δ_i/γ_i hebt die gemischten Terme
(x_i − x_i*)(z_i − z_i*) auf. Außerdem ist (W y)_i = h (b_i1 (θ + w) + b_i2 (1 − θ − w)), also (W y)_i − I_i = −I_i G + m_i v.
Aus x + y + z = 1 folgen G = a_1 + a_2 + ζ_1 + ζ_2 und v = θ G − a_1 − ζ_1.

Der Anteil p_1 y_1/h = θ + w liegt in [0, 1], also w in [−θ, 1 − θ].

**Schritt 2, Satz 1.** Mit μ_i I_i = κ und M = max |m_l|: Aus κ ≤ k_i/(4 P_i) und λ_i ≥ 1/2 folgt K_i ≥ 2κ, also ist
Σ K_i ζ_i² + κ G (a_1 + a_2) ≥ κ G²/2 + κ (ζ_1² + ζ_2²). Die m-Terme sind (wegen λ_i ≤ 1) höchstens
M (|G| + |v|)(|a_1| + |a_2|) ≤ M (3 G² + 4 v² + 2 (ζ_1² + ζ_2²)), und stets gilt
v² ≤ 3 h (a_1² + a_2²) + (3/2)(G² + ζ_1² + ζ_2²): für h ≥ 1/2 als Mittel der beiden
Abschätzungen aus v = θ G − a_1 − ζ_1 und v = −(1 − θ) G + a_2 + ζ_2, mit θ² + (1 − θ)² ≤ 1; für h < 1/2 wegen |v| ≤ h ≤ G.
Zusammen höchstens M (9 G² + 8 (ζ_1² + ζ_2²) + 12 h (a_1² + a_2²)). Dafür reichen 18 M < κ und 24 M P_i < b_ij.

**Schritt 3, Satz 2.** *Fall h ≥ η:* Ersetze h im ersten Term von (1) durch η. Das verkleinert ihn, weil (W y)_i = h (I_i + w m_i) ≥ 0 ist. Bei festem (a, ζ) ist der Rest affin in w und an den
Enden w = 1 − θ und w = −θ gleich F_1 und F_2. *Fall h < η:* Lass den ersten Term weg und setze v = τ G mit G = 1 − h > 0. Dann
liegt τ = h w/(1 − h) zwischen σ w_2 und σ w_1. Das Minimum über ζ ist eine Funktion von (w, τ), die nach Abzug von c τ² in jeder der beiden Variablen einzeln
konkav ist. Sie ist also positiv, wenn sie an den vier Ecken positiv ist. Das ist (B2).

## 6. Eignung für die Folgerung und Verhalten am Rand

- **Minimum:** V ist im Gleichgewicht null und sonst in jedem Zustand mit h > 0 positiv, weil λ_i > 0 ist.
- **Beide Städte nahe y = 0:** h → 0, also V → ∞.
- **Nur eine Stadt nahe y = 0:** V bleibt **endlich**. Das schadet hier nicht: V' < 0 gilt auch bei y_1 = 0, y_2 > 0.

**Satz 3 (Folgerung).** Voraussetzungen, vollständig:

1. Zwei Städte, W nichtnegativ und irreduzibel (W_12 > 0, W_21 > 0), alle γ_i, δ_i > 0.
2. e = (x*, y*, z*) ist ein endemisches Gleichgewicht: zulässig (alle Anteile ≥ 0), stationär, y* ≠ 0.
3. Es gilt B0, oder es gilt B für irgendwelche μ_1, μ_2 < 1 und 0 < η < 1.

Dann ist e das einzige endemische Gleichgewicht, und **jede Lösung mit zulässigem Start und y(0) ≠ 0 läuft gegen e**. Es genügt, wenn
anfangs nur eine Stadt infiziert ist. „Lösung“ heißt: Die Modellgleichungen gelten für alle t ≥ 0, bei t = 0 mit einseitiger Ableitung.
Eine Lösung zu jedem zulässigen Start gibt es für alle t ≥ 0, sie ist eindeutig und bleibt
zulässig; das ist in `stufe1/konvergenz/SATZ.md`, Satz 1, bewiesen und keine Annahme. R0 > 1 kommt nicht vor. e muss gegeben
sein, weil B0 und B davon abhängen.

**Zusatz (bekannter Fall, Kontrolle).** Ist W_ij = u_i v_j mit u, v > 0, γ_1 = γ_2 und R0 > 1, dann gilt dasselbe, ohne dass über
das Gleichgewicht etwas vorausgesetzt wird. Das ist Proposition 2 von Gatti und Como für zwei Städte.

*Beweis.* Satz 4 aus `stufe1/konvergenz/SATZ.md` mit G = {zulässig, y ≠ 0}, L = V, D = V'. Auf G ist h > 0, also sind V und V' dort stetig,
V' ist die echte Ableitung, V hat in e ein strenges Minimum, und V' < 0 außer in e (Satz 1, Satz 2). Aus V ≤ c folgt
h ≥ exp(−c − 1) (hier ist h* = 1). Die zulässigen Zustände mit dieser Schranke sind kompakt und liegen in G.
In Lean ist `log 0 = 0`, V hat dort bei y = 0 also einen endlichen Scheinwert. Auch V' hat einen, weil Lean h*/0 = 0 setzt. Deshalb gehört y = 0 nicht zu G, und h > 0 wird überall mitgeführt.

## 7. Eigene Widerlegungsversuche (Hinweis, kein Beleg)

`check_exact.py` (exakte Brüche), `search.py SEED` (Suche), Ausgaben in `results/`.

- Gleichung (1): 500 von 500 Zufallsfällen exakt, verfälschte Formel in 500 von 500 bemerkt.
- Positivkontrolle Rang eins, γ_1 = γ_2: B0 in 300 von 300, B in 360 von 360 Fällen erfüllt.
- 60 Zufallssysteme mit B, jeweils mit den Gewichten, die B am knappsten erfüllen: kein Zustand mit V' ≥ 0. Abgedeckt sind y nahe 0 gemeinsam und einzeln
  (bis 10⁻¹⁰), eine Stadt genau bei 0, z nahe z*, Umgebung des Gleichgewichts, danach lokale Optimierung.
- Reichweite bei allgemeinen Zufallsraten (je 120, R0 > 1,05): B in 41 („moderate“), 14 („wide“), 1 („slow“). Die Bauform selbst,
  ohne B, auf dem Suchgitter in 51, 19 und 1. Der Gegenspieler hat mehr Fälle gerechnet
  (`gegenspieler/runde-02-gekoppelt.md`): B0 in 0 von 6.000 Zufallsfällen, B in 39 %, 13 % und 0,6 % von je 2.000, und durch B
  gehen bis zu 25 %, 40 % und 77 % der Fälle verloren, in denen die Bauform trägt. Bei langsamem Immunitätsverlust fern vom Rang eins trägt die Bauform kaum.
- Vergleich mit dem klassischen Satz aus `stufe1/klassisch/` (`overlap.py`, je 120 Systeme, Untergrenzen für „gekoppelt“):

  | Raten | beide | nur klassisch | nur gekoppelt | keiner |
  |---|---|---|---|---|
  | allgemein: moderate, wide, slow | 34, 8, 0 | 64, 43, 17 | 12, 10, 0 | 10, 59, 103 |
  | höchstens 5 % neben Rang eins: moderate, wide, slow | 99, 36, 6 | 2, 21, 12 | 19, 50, 53 | 0, 13, 49 |

  Die beiden Sätze ergänzen sich: Der gekoppelte gewinnt vor allem nahe Rang eins und bei langsamem Immunitätsverlust.
- Das Beispiel aus `ZIEL.md`, Punkt 4, wird **nicht** abgedeckt (Suche, kein Nachweis).

## 8. Wiederholen

Python 3 mit numpy und scipy. `python check_exact.py` (1 s), `python compare_classical.py` (wenige s),
`python search.py 1` (1 min), `python overlap.py` (15 s).

## 9. Lean

Städte 1 und 2 heißen dort `0` und `1`. Dateien in `lean/SIRS/TwoCity/`, kein `sorry`.

| Klartext | Lean |
|---|---|
| Funktion V, ihre Ableitung entlang von Lösungen | `Coupled.lean`: `coupledV`, `hasDerivWithinAt_coupledV` |
| strenges Minimum; V groß, wenn beide Städte nahe y = 0 | `coupledV_pos`, `coupledV_ge` |
| „V' < 0 in jedem Zustand mit y ≥ 0, y ≠ 0 außer im Gleichgewicht“ | `CoupledStrictlyDecreasing` |
| Gleichung (1) | `CoupledTheorem.lean`: `coupledVdot_eq` |
| Bedingung B0, Satz 1 | `CondB0`, `strictlyDecreasing_of_condB0` |
| Bedingung B, Satz 2 (B1 als „Form positiv definit“, nicht über Hauptminoren) | `CondB`, `strictlyDecreasing_of_condB` |
| λ_i > 0, also alle Gewichte positiv | `weights_pos`, `weights_pos_of_κ` |
| P_1 m_1 + P_2 m_2 = γ_1 − γ_2 | `m_eq_γ` |
| Bekannter Rang-eins-Fall mit γ_1 = γ_2 (bekannt, Gatti und Como) | `condB0_of_rankOne`, `strictlyDecreasing_of_rankOne` |
| Satz 3 | `CoupledConvergence.lean`: `tendsto_of_condB0`, `tendsto_of_condB`, `globallyStable_of_condB0`, `globallyStable_of_condB` |
| Allgemein: „gekoppeltes V sinkt“ gibt Konvergenz, beliebig viele Städte | `tendsto_of_coupledStrictlyDecreasing` |
| Schranke h ≥ h* exp(−c/h* − 1) aus V ≤ c | `exists_lower_bound_h` |
| Zusatz zum bekannten Rang-eins-Fall mit R0 > 1 | `globallyStable_of_rankOne` |
| Satz 3 für E1, E2, E3 | `ex1_globallyStable`, `ex2_globallyStable`, `ex3_globallyStable` |
| E1, E2 (Bedingung B), E3 (Bedingung B0), je mit R0 > 1, det W ≠ 0, γ_1 ≠ γ_2 | `CoupledExamples.lean` |

**Nicht in Lean:**

- Die klassische Bauform versagt bei E2 (nur exakte Rechnung, vom Prüfer und vom Gegenspieler unabhängig bestätigt).
- Die Bedingungen gelten auf offenen Mengen.
- „m_1 = m_2 = 0 genau dann, wenn W Rang eins hat und γ_1 = γ_2 ist“. In Lean steckt nur: Aus Rang eins und γ_1 = γ_2 folgt m = 0,
  innerhalb des Beweises von `condB0_of_rankOne`.
- „Form positiv definit“ ist gleichwertig zu „vier führende Hauptminoren > 0“. Der Prüfer hat das in
  `pruefungen/code/pr010_plain.lean.txt` (`condB_iff`) bewiesen, außerhalb von `lean/`.
- Für μ = 0, Rang eins und γ_1 = γ_2 ist V bis auf einen Faktor die Funktion von Gatti und Como.
- B0 und B sind bei W_ii = 0 unerfüllbar.
- Der Satz in `stufe1/klassisch/` deckt E1 ab, E2 nicht (exakte Rechnung).
- Alle Angaben zur Reichweite (Abschnitt 7) und zur Neuheit.

Das endemische Gleichgewicht ist eine Voraussetzung der Sätze 1 bis 3. Dass es bei R0 > 1 eines gibt, ist in
`lean/SIRS/Dynamics/Equilibrium.lean` bewiesen. Es muss aber bekannt sein, um B0 oder B nachzurechnen.
