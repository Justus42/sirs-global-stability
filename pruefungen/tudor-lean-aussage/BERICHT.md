# Vorablesung: Lean-Aussagen zu Tudors Vermutung von 1985

26.12.2026, Leser: Claude Opus 5.6 (KI), andere Sitzung als der Verfasser, am Beweis nicht beteiligt.
**Gelesener Stand:** Zweig `claude/project-thread-ts8lra`, Commit `5afee79`, `lean/SIRS/AgeGroups/Statement.lean` (sha256 `d447212ebf6272a2…`), `verallgemeinerung/tudor-lean/AUSSAGE.md` (sha256 `b268f8161f41531c…`). Zuerst Tudor am Volltext gelesen, S. 136, 137, 139 und 141 bis 143 als Bild. Es gibt noch keinen Lean-Beweis, der Status der Aussagen bleibt **behauptet**.

## 1. Urteil

**Passt. (a), (b), (c) und (c+) können unverändert bewiesen werden.** Modell, Voraussetzungen und Zitat stimmen mit Tudor überein, die Zahlenbeispiele auch.
**Eine Änderung ist nötig, aber nur an der Zusammenfassung `ConjectureFailsTheorem`** (Befund 1). Dazu drei kleine Ergänzungen im Klartext (Befunde 2 bis 4).

| Frage | Ergebnis |
|---|---|
| Gleichungen (2.4a), (2.4b), mit (2.3a), (2.3b) und ρ_n = 0 | **ja**, Glied für Glied verglichen |
| Matrix A, S(A) > 0 | **ja**. Das S in `SAPositive` ist eindeutig, weil jeder Nenner ρ+μ+θ+ε positiv ist |
| B, Inneres von B, M, lebenslange Immunität, γ_i > θ_i | **ja** |
| Zitat S. 142/143 | **wörtlich richtig**. „γ_i > θ_i“ steht im Seitenbild von S. 142 eindeutig da, der Vorbehalt in AUSSAGE.md kann entfallen |
| (a), (b), (c), (c+) gleich Klartext | **ja** |
| (c) als Aussage über Verläufe | **ja**. Verneint wird die übliche Stabilität für alle Zeiten t ≥ 0, `not_stableIn_iff` ist ohne `sorry` bewiesen |
| Leer, trivial, unerfüllbar? | (a) bis (c+) **nein**. `ConjectureFailsTheorem`, zweite Hälfte: **trivial beweisbar**, Befund 1 |
| Übersetzt | **ja**, Lean 4.37.1, nur die üblichen drei Axiome |

## 2. Befunde

**Befund 1, zu ändern: `¬ StableHalf 3` ist in dieser Form fast geschenkt.** `Assumptions` erlaubt Kontakte null. Hat nur Gruppe 1 Kontakte, und nur in sich, dann gibt es ein inneres Gleichgewicht. Wer aber mit Infizierten nur in Gruppe 3 startet, steckt niemanden an und läuft nie hinein. Damit ist die zweite Hälfte schon falsch, ohne jede Instabilität. Das ist in Lean bewiesen (`stableHalf_fails_trivially` in `code/PrueferCheck.lean.txt`).
Tudor hat diesen Fall sicher nicht gemeint: Auch sein Korollar 3.3 und Theorem 3.8 stimmen dann nicht (nur λ_33 = 4: Gleichgewicht S = (1, 1, 1/2), I = (0, 0, 1/4) auf dem Rand). Ein Gutachter könnte die Zusammenfassung deshalb als Scheinwiderlegung lesen. `ThreeGroupsTheorem` selbst ist nicht betroffen, denn es verlangt `Positive`.
**Vorschlag:** in `ConjectureFailsTheorem` die Vermutung nur für positive Raten und Kontakte widerlegen, also `P.Positive` als weitere Voraussetzung. Das ist die stärkere Aussage und folgt genauso direkt aus (b) und (c) (`fails_of_examples`, dort bewiesen):

```lean
def ConjectureFailsTheorem : Prop :=
  (¬ ∀ P : Params 4, P.Assumptions → P.Positive → P.interiorEquilibria.Subsingleton) ∧
  (¬ ∀ P : Params 3, P.Assumptions → P.Positive → ∀ e ∈ P.interiorEquilibria,
    StableIn P.field (box 3) e ∧
      ∀ u : ℝ → State 3, Solves P.field u → u 0 ∈ box 3 \ healthy 3 → Tendsto u atTop (𝓝 e))
```

Ebenso gut: `P.Positive` als Voraussetzung in `UniqueHalf` und `StableHalf` selbst, mit einem Satz dazu.

**Befund 2, Klartext ergänzen: Kontakte null.** Bei „bei Tudor nur stillschweigend“ fehlt, dass er zusammenhängende Kontakte braucht. Der Satz „Dass es eines gibt, ist Tudors Theorem 3.8“ gilt sonst nicht. Und „Wer nur das Anziehen meint, braucht für drei Gruppen (c+)“ stimmt nur bei positiven Kontakten.

**Befund 3, Klartext ergänzen: Die Kontakte sind auch nicht wechselseitig.** In Tudors eigener Kontaktform S. 143 ist λ_ij·N_j = λ_ji·N_i, es gibt also gleich viele Kontakte von i nach j wie von j nach i. Beide Beispiele erfüllen das nicht (drei Gruppen: 772 gegen 100 zwischen Gruppe 1 und 3). Tudor verlangt es nirgends, die Widerlegung bleibt gültig. In die Liste „nicht enthalten“ gehört: „Ob es solche Beispiele auch mit wechselseitigen Kontakten gibt, ist hier nicht gesagt.“

**Befund 4, Klartext ergänzen: welche Fassung fällt.** Siehe Abschnitt 3. Vor allem: (c) und (c+) sagen nicht, wohin die Verläufe stattdessen gehen.

**Hinweis 5, kein Mangel:** (a) ist stärker als der Klartext „inneres Gleichgewicht“: Verlangt wird nur I_i > 0, nicht die Lage in B.

## 3. Welche Lesarten fallen?

| Lesart | Folge |
|---|---|
| „unique“, für jede Zahl von Gruppen | **falsch** durch (b). Bis drei Gruppen richtig durch (a), über fünf und mehr steht nichts da |
| „asymptotic stability region“ = stabil und anziehend | **falsch** ab drei Gruppen durch (c). Tudor definiert den Ausdruck nicht. S. 142 fasst er Theorem 3.7 mit „globally asymptotically stable“ zusammen, das stützt die Lesart |
| nur anziehend, vier Gruppen | **falsch** schon durch (b) |
| nur anziehend, drei Gruppen, positive Kontakte | **falsch** nur mit (c+) |
| ohne γ_i > θ_i, nur S(A) > 0 | auch **falsch**, die Beispiele erfüllen beides |
| Tudors Kontaktform λ_ij = b_i·a_j, seine Masernwerte | **nicht berührt**, beide Beispiele haben diese Form nicht |
| Stabilität bei einer oder zwei Gruppen | **nicht berührt** |
| Es gibt ein inneres Gleichgewicht (Theorem 3.8) | **nicht berührt** |

## 4. Zahlen, eigenes Programm

`code/pruefer.py`, nur nach Tudor geschrieben, liest alle Größen aus der Lean-Datei. Ausgabe in `code/pruefer.txt`. Das Programm des Verfassers habe ich nicht verwendet. Voraussetzungen, Gleichgewichte, Zahl der Lösungen und Vorzeichen sind exakt gerechnet, die Lage der übrigen Lösungen auf rund 180 Stellen. Zeilen mit „~“ sind Gleitkomma und nur ein Hinweis.

| | drei Gruppen | vier Gruppen |
|---|---|---|
| Voraussetzungen und Positivität | erfüllt | erfüllt |
| S(A) | 408,46 | 2527,78 |
| größter durch kleinster Kontakt | 24,2 | 947,5 |
| Gleichgewichte aus AUSSAGE.md | exakt bestätigt | alle drei exakt bestätigt |
| Zahl der inneren Gleichgewichte | **genau 1** | **genau 3** |
| Eigenwerte mit positivem Realteil (Routh, exakt) | **2** (≈ 0,156 ± 11,25 i) | außen je 0, Mitte 3 |

- **Zahl:** Die Gleichungen für die Neuinfektionen sind n quadratische Gleichungen mit genau 2ⁿ Lösungen. Alle sind einfach und bestimmt, die übrigen liegen außerhalb von B, sind nicht reell oder liegen im Unendlichen. „Genau drei“ steht nicht in Lean, im Text darf es nur als Rechenergebnis stehen.
- **Welche Größen sind null?** Stimmt: nur ε_i (lebenslange Immunität) und ρ in der letzten Gruppe (S. 137, „so ρ_n = 0“).
- **Verläufe (~):** Ein Start mit Abstand 5·10⁻⁹ vom Gleichgewicht ist im Beispiel mit drei Gruppen später 0,28 entfernt und kommt bis t = 200 nicht zurück. Das passt zu (c) und (c+).
- **Umrechnungen** (zwei Wochen, 5 Prozent, 60 und 80 Jahre) stimmen. Den Vergleich mit den älteren Beispielen habe ich nicht geprüft.

**Zu (a), eigener kurzer Beweis, auch mit Nullen.** Zwei Gleichgewichte, Verhältnisse f_i der Ansteckungsraten F_i, r_i der Infizierten, e_i der Neuinfektionen, σ_i der Empfänglichen. Jedes f_i liegt zwischen min r und max r, jedes r_i zwischen den e_1, …, e_i, und e_i = f_i·σ_i. Gruppen mit F_i = 0 zählen nicht mit.
Sei max r > 1, sonst vertauschen. Ist m die Gruppe mit größtem e, dann ist σ_m ≥ 1, und eine Gruppe vor m hat f < 1. Also ist min r < 1. Ist l die Gruppe mit kleinstem e, dann ist ebenso σ_l ≤ 1, und eine Gruppe vor l hat f > 1. Bei drei Gruppen sind m und l also 2 und 3. Ist m = 2 und l = 3, dann ist σ_2 ≥ 1 ≥ σ_3, also f_3 ≥ 1 und damit e_3 ≥ σ_2 ≥ 1, Widerspruch zu e_3 < 1. Der andere Fall geht spiegelbildlich.
Eine Suche über je 4000 Läufe fand bei zwei und drei Gruppen nichts, bei vier Gruppen sieben Beispiele (Positivkontrolle).

## 5. Beweisidee zu (c+)

**Kein offensichtlicher Fehler.** Geprüft habe ich:
- f(x) − f(y) = J((x+y)/2)·(x−y) gilt exakt, weil die Gleichungen quadratisch sind, und der Mittelpunkt bleibt in der Kugel.
- Die Form gibt es, weil kein Eigenwert auf der imaginären Achse liegt: P mit PJ + JᵀP positiv definit. Sie ist irgendwo positiv, weil J Eigenwerte mit positivem Realteil hat.
- Baire: Die Mengen „ab Zeit n in der abgeschlossenen Kugel“ sind abgeschlossen, das braucht stetige Abhängigkeit vom Startwert.

**Aufpassen:** den offenen Bereich zuerst ins Innere von B legen. Das Rückwärtsrechnen gilt nur über die feste Zeit n und nur nahe am schon bekannten Verlauf, für beliebige Zustände können Rückwärtsverläufe B verlassen. Kugel klein genug für die Form wählen.

## 6. Nicht geprüft

Handbeweis `tudor-eindeutigkeit/BEWEIS.md`, die in AUSSAGE.md Abschnitt 4 genannte Literatur, die DOI (Seite hier gesperrt), die Aufwandsschätzung.

## 7. Nachtrag: geänderte Aussagen, Commit `ef6b73e` (Pull Request 317)

Gelesen ist der Unterschied zu `5afee79` in `Statement.lean` (sha256 `8d50d787c8462979…`) und `AUSSAGE.md` (sha256 `68223857a14417a1…`).

**Urteil: passt, die Befunde 1 bis 4 sind erledigt.**
- `UniqueHalf` und `StableHalf` verlangen jetzt `P.Positive`. Damit ist `ConjectureFailsTheorem` die in Befund 1 vorgeschlagene Aussage, das Beispiel mit Kontakten null greift nicht mehr. Der Kommentar bei `TudorConjecture` sagt offen, dass die Einschränkung nicht bei Tudor steht und warum sie die Widerlegung stärker macht.
- Modell, Voraussetzungen, Zahlen der Beispiele und die Aussagen (a), (b), (c) sind unverändert.
- (c+) ist aus der Lean-Datei entfernt und im Klartext als nicht bewiesen gekennzeichnet. Für drei Gruppen ist die Lesart „nur anziehend“ damit offen, das steht so da.
- Die Ergänzungen zu verbundenen und wechselseitigen Kontakten und dazu, wohin die Verläufe laufen, sind richtig.

**Nicht geprüft:** die Lean-Beweise in Pull Request 317. `code/PrueferCheck.lean.txt` gehört zum alten Stand `5afee79`; `stableHalf_fails_trivially` gilt für die neue Fassung absichtlich nicht mehr.
