# Prüfung: SAIRS mit Impfung auf Städtenetzen, κ > γ und damit alle Raten (Handbeweis)

24.12.2026 (Ortszeit), Prüfer: Claude Opus 5.6 (KI), eigene Sitzung, am Beweis nicht beteiligt.
**Geprüfter Stand:** `ab65384822db07a9898b5c729cee5c82b1816f8b` (aufgesetzt auf `5e82afd`), Datei `verallgemeinerung/impfung-netz-kappa-gross/SATZ.md`. Der frühere Stand `e31fd64` ist dadurch ersetzt. Dessen Abschnitt 5 ist inhaltlich gleich geblieben.
Programme und Ausgaben: `code/netz-kappa-gross/`, `sh run_all.sh`, etwa 90 Sekunden auf vier Kernen.

## 1. Urteil

| Gegenstand | Urteil |
|---|---|
| **Satz und Beweis in `impfung-netz-kappa-gross/SATZ.md`** | **bestanden.** Jeder Schritt nachgeleitet, keine Lücke gefunden, kein Gegenbeispiel gefunden |
| Fallunterscheidung | **vollständig**, auch an den Rändern |
| Gleichheitsfall (Abschnitt 7) | **bestanden** |
| Benutzte Stellen: [A] 2, 3, 8; [N] Zeile (a) mit ν ≥ κ; [I] Teil B und D | **bestanden**, Umfang in Abschnitt 4 |
| Gemischte Netze | gerechnet, keine Verletzung |

> **Aussage:** SAIRS mit Impfung in n Städten, jede mit eigenen Raten, α > 0, γ + μ > 0, übrige Raten ≥ 0, W^A + W^I irreduzibel, X > 0. Ist R0 > 1, dann läuft jeder Verlauf mit Infizierten in das eine Gleichgewicht mit Infizierten, und es ist stabil gegen kleine Störungen.

**Was das nicht heißt:** Der Status bleibt **behauptet**. Nach Abschnitt 4 des Protokolls gilt ein Beweis erst mit Lean als geprüft. Prüfer und Verfasser sind dasselbe Modell, kein Mathematiker hat das gelesen. Ob der Satz neu ist, habe ich nicht untersucht.
Der Satz setzt fünf Beweise zusammen. [A] benutzt für Q < 0 den Text [L] (`impfung-netz-langsam/SATZ.md`, Abschnitt 6 und 7). Diesen Teil habe ich nicht von Hand nachgeprüft, er steht in `pr-153.md` als bestanden. Meine Netzrechnung enthält solche Städte.

## 2. Befunde, nach Schwere

**Schwer: keine. Mittel: keine.**

### Klein, alle nur im Text

1. **Abschnitt 1, „Idee“:** Φ folge „aus dem Mittelwertsatz“. Gemeint ist die Ungleichung zwischen arithmetischem und geometrischem Mittel, so steht es richtig in Abschnitt 6. Der Mittelwertsatz ist etwas anderes.
2. **Abschnitt 5, Schritt 5:** (9) gelte „also auf einem Intervall [β₀, 1]“. Für großes s gilt (9) für kein β ≤ 1, dann ist das Intervall leer und es ist nichts zu zeigen. Ein Halbsatz genügt.
3. **Abschnitt 11, Punkt 1 und 3, und der Kopf** sind nach dieser Prüfung veraltet („von niemandem sonst gelesen“, „gemischte Netze sind nicht gerechnet“).
4. **Nach dem Mergen veraltet:** Die Angaben „offen“ für κ > γ in [A], Abschnitt 1 und 10, in [N], Abschnitt 1 und 10, und in der Tabelle von [I], Abschnitt 1. Dort fehlt ein Hinweis auf diesen Satz.

## 3. Der Beweis, Schritt für Schritt

Alles von Hand nachgeleitet, die Umformungen zusätzlich in exakten Brüchen vom Modell aus (`alg_exact.py`, `kern_exact.py`).

- **Fallunterscheidung.** Bleibt κ > γ, δ > 0: Bei ν ≥ κ ist δ(κ − ν) ≤ 0 ≤ Γ(ν + μ + δ), also [N] (a). Bei ν < κ und „<“ ist (γ − ν)(α + κ − ν) > 0 und der zweite Faktor positiv, also ν < γ < κ, und das ist genau [I], Teil B. Alles andere ist (0). Geburten kürzen sich in allen Differenzen heraus. γ = 0 < μ und ν = μ = 0 sind erlaubt und machen nichts kaputt.
- **Abschnitt 3 und (2).** (1) folgt aus dem Modell. (2) folgt aus [I], Formel (3), geteilt durch c_iJ_i*. Weggelassen werden nur Glieder ≥ 0.
- **Wahl von η.** E ist affin und an beiden Enden positiv, auch für ν > 1. g ist bei β = 1 stetig, g(0) > 1 in beiden Fällen (für β ≤ 1, weil G + θGβ > 1 + θ ist), g(η₁) = 0. Also gibt es η.
- **(4), (5), M > s.** Stimmen. M > s braucht κ > 0, das ist hier gegeben.
- **(6).** Stammfunktionen, Vorzeichen, S ≥ 0 und stetig differenzierbar stimmen. Die Ableitung von σ_K hat bei ζ = 1 einen Knick, das stört nicht.
- **(7).** Beide Fälle der Zerlegung und ρ = θ − (1 + θβ)g₁ > 0 stimmen, auch für g₁ < 0.
- **Abschnitt 5 (𝒦 ≥ 0).** Schritt 1 bis 7 stimmen. Einzeln geprüft: das Minimum über M mit beiden Fällen, auch e ≤ 0. Die Tangente in Schritt 2, zusätzlich mit Intervallrechnung ln(2 + ζ) − Y > 0,0081 auf (0, 1]. In Schritt 3 die kritischen Stellen und die Schranke aus (9), die dort wirklich gebraucht wird. In Schritt 5 die Konkavität und alle Enden, auch die Grenze β → ∞. In Schritt 7 die Zahl der Vorzeichenwechsel in (ii) und (iii) und der Fall K'(1) < 0.
- **Abschnitt 6 (Φ ≥ 0).** Beide Umformungen und die Quadrate stimmen. Die Koeffizienten von ϱ und 1/ϱ sind ≥ 0, weil s ≤ M ist.
- **Abschnitt 7 (Gleichheit).** Dann ist γ > ν und deshalb ν < γ < 1. Z' = −(m(1 − ν)/Δ)Z ist exakt. Z ist auf der Limesmenge beschränkt, also dort Z = 0. V muss nur auf ganzen Verläufen in der Limesmenge fallen, und nur dort wird es benutzt.
- **Abschnitt 8.** z und M sind auf dem betrachteten Verlauf nach unten durch positive Zahlen beschränkt, V ist also auf dem Grenzverlauf stetig und konstant. Jede Stadt verbraucht nur ihre eigenen Glieder aus [I], (3), deshalb dürfen die Fälle gemischt werden.

## 4. Die benutzten Vorgänger

- **[A], Abschnitt 2, 3, 8:** Bezeichnungen, Einheiten, der Faktor 1/Γ_i und die Reihenfolge der Schlüsse stimmen, auch für δ = 0.
- **[N], Zeile (a), hier nur mit ν ≥ κ:** Dann ist K ≥ 0, es genügt C = D = 0, und (Z) folgt allein aus der Konvexität von h. Lemma 1, das die übrigen Fälle von (a) braucht, habe ich auch nachgeleitet.
- **[I], Teil B:** Umrechnung auf das Modell ohne Impfung und die Folgerung in `infektionsverlauf/SATZ.md`, Abschnitt 3 und Schritt 4 (Typ II) stimmen. Auf der Limesmenge sind die ℓ_l positiv, weil dort x ≤ 1 ist.
- **[I], Teil D:** Kennzeichnende Gleichung, Re H > 0 und der Schluss über die Stadt mit dem größten |â_i|/a_i* stimmen, für δ = 0 nach [A], Abschnitt 8, Punkt 6.

## 5. Eigene Rechnungen

Bis auf die exakten Programme und die Intervallrechnung ist das Gleitkommarechnung, also ein Hinweis und kein Beleg.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `alg_exact.py` | (1), (3), (4), M ≥ s, ρ, (7), Φ, vom Modell aus, in Brüchen, 1.000 von 3.000 Städten mit Gleichheit in (0) | stimmt | falsches Vorzeichen bei (ν − 1) fällt auf |
| `kern_exact.py` | (8), (11), kritische Stellen in Schritt 3 und 4 | stimmt | keine |
| `kern_num.py`, `recheck.py` | 𝒦 ≥ 0 in 36 Millionen Zuständen, dazu 400 Abstiege und 24.000 Zustände mit 700 Stellen (Logarithmen bis ±300) | nie verletzt. Fünf leicht negative Werte der Abstiege sind Rundung, mit 80 Stellen positiv | zwei falsche Fassungen: verletzt |
| `steps.py` | jede einzelne Abschätzung in Schritt 2 bis 7 | stimmt | ohne (9) fällt Schritt 3, wie erwartet |
| `adv.py`, `mpF.py` | F > 0 für eine Stadt mit (0), auch gezielte Suche über Raten und Zustand | rund 14.000 Zustände, 113 Abstiege, nie negativ. Leicht negative Werte mit 80 Stellen nachgerechnet: positiv | keine eigene |
| `net.py` | V' ≤ 0, V aus dem Text, Modell in den alten Raten mit Geburten, 6.000 Netze mit 1 bis 4 Städten | nie positiv | ohne erstes Glied von S: 65 von 800 Netzen positiv. Ohne zweites: 3. Ohne den Faktor 1 + θβ: 3, **beide schwach** |
| `hist.py` | (Z) aus [N] für Zeile (a) mit ν ≥ κ, 60.000 zufällige Vergangenheiten | nie verletzt | außerhalb von (a): 16.349 von 60.000 verletzt |
| `sim.py` | 120 simulierte gemischte Netze, 2 bis 5 Städte | alle am Ende im Gleichgewicht | keine |

**Gemischte Netze.** 3.000 der Netze in `net.py` mischen (0), κ ≤ γ, δ = 0 und [I], Teil B. In `sim.py` kommen [N] (a) und Städte mit Gleichheit in (0) dazu. Enthalten sind Netze, in denen nur ein Stadium ansteckt, dünne Netze (Ring), ν = 0, μ = 0, κ = 0, ν + μ = Γ, ν nahe κ und κ nahe γ.
**Nicht gerechnet:** V' in Netzen mit einer Stadt nach [N] (a) oder mit Gleichheit in (0). Diese Fälle sind je Stadt geprüft (`hist.py`, `alg_exact.py`) und im Netz nur simuliert.
