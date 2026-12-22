# Gegenspieler, Runde 3: Gegenbeispiel bei langsamem Immunitätsverlust?

Stand 22.12.2026, Claude Opus 5.6. Kein Mathematiker hat das gelesen. Dieser Bericht ist kein Prüfurteil nach Abschnitt 4 des Protokolls.

**Antwort:** Kein Gegenbeispiel gefunden. Stattdessen ergab der Grenzfall δ → 0 ein Argument, das sich auf alle Raten ausdehnen ließ: Es
kann keines geben. Es steht in `stufe4/zeitmittel/SATZ.md`. Status: **behauptet**, Beweis von Hand, nicht in Lean, ungeprüft.
Alles Folgende ist Numerik oder Skizze, also nur **Hinweis**.

## 1. Grenzfall δ → 0

- **Große Ausbrüche.** Ein Ausbruch senkt x_i von a_i auf b_i, danach lässt die Immunität langsam nach. Der nächste Ausbruch kommt, wenn sich
  Wachstum und Rückgang der Infektion seit dem letzten ausgeglichen haben. Ein Zyklus mit einem Ausbruch je Umlauf ist unmöglich: Während des Ausbruchs
  wäre das passende Mittel von x_i das logarithmische Mittel von a_i und b_i, dort ist die Wachstumsrate null. In der Erholung liegt schon das
  geometrische Zeitmittel von x_i darüber. Über einen geschlossenen Umlauf nimmt die Infektion also zu, der nächste Ausbruch kommt früher und fällt kleiner aus.
- **Schwach gekoppelte Städte im Gegentakt** waren mein bester Kandidat. Einschleppung von außen macht den nächsten Ausbruch aber nur noch früher. Eine kleine
  Probe mit zwei gleichen Städten und Kopplung bis 10⁻²⁰ lief immer ein (54 Verläufe, Programm nicht abgelegt).
- Der Vergleich „geometrisches gegen anderes Mittel“ ist der Keim des allgemeinen Arguments. Dort sind auch mehrere Ausbrüche je Umlauf und
  unregelmäßige Verläufe erfasst.

## 2. Direkte Suche nach periodischen Lösungen

`code/r3_cycles.py`. Die Ansteckung bekommt einen Zusatzfaktor φ^q, φ = geometrisches Mittel der y_i/y_i*. Bei q = 0 ist es unser Modell, das
Gleichgewicht hängt nicht von q ab, bei genügend großem q gibt es Zyklen. Ein Randwertlöser sucht zu gegebener Größe A (Höchstwert von ln φ) den Zyklus und das q, das
er braucht. Er findet auch instabile Zyklen. **Ein Gegenbeispiel wäre q(A) = 0.** q misst also die Dämpfung: Wie viel Anfachung müsste man zugeben, damit die Schwingung bleibt?

- **Positivkontrolle:** In 9 von 12 Netzen fand das Verfahren Zyklen, die ein zweites Verfahren nach einem Umlauf wieder am Start sieht (Abweichung unter 2·10⁻⁷).
  In einem Fall (1 Stadt) reichte die Genauigkeit nicht, in zwei Fällen (1 Stadt) gab es für q ≤ 50 keinen Zyklus zu finden.
- **Suche:** 150 zufällige Netze mit 2 bis 6 Städten, auch gerichtete Ringe. In 128 ließ sich eine Zyklenschar verfolgen, bis höchstens A = 4. **q wurde nie null.**

| Verteilung | verfolgt | kleinstes q | kleinstes q geteilt durch das kleinste δ_i/γ_i | kleinstes q(A)/q(0) |
|---|---|---|---|---|
| slow | 49 von 50 | 0,0066 | 1,5 | 0,75 |
| wide | 39 von 50 | 0,0031 | 3,0 | 0,75 |
| extreme | 40 von 50 | 3,2·10⁻⁶ | 1,35 | 0,79 |

**Schwächste Dämpfung:** Sie geht mit δ gegen null, eine feste Schranke gibt es nicht. Gemessen an δ/γ blieb sie in dieser Stichprobe aber über 1,35.

- Kleinstes q: vier Städte, W_12 = 0,0066, W_21 = 0,208, W_23 = 0,0173, W_34 = 112, W_41 = 0,00286, W_44 = 111, sonst 0, γ = (1,69; 20,1; 30,8; 82,2),
  δ = (0,0179; 0,0225; 0,000463; 0,000196). Ungerundet entsteht es beim erneuten Lauf.
- Zwei Städte, bei denen große Schwingungen relativ schwächer gedämpft sind als kleine: W = [[0,9378; 17,8423], [0,8417; 0,0013]], γ = (0,2032; 0,2094),
  δ = (0,0015; 0,0007). q fällt von 0,223 (klein) auf 0,177 (A = 3).

**Grenzen:** q(A) fiel in manchen Netzen mit der Größe, und größere Schwingungen als A = 4 (nach oben) hat der Löser nicht erreicht. Verfolgt wurde nur die Schar, die bei
wachsendem q zuerst entsteht. Die Suche allein schließt ein Gegenbeispiel also nicht aus. Eine gezielte Optimierung der Dämpfung über die Raten habe ich **nicht** gemacht. Nach dem Argument in
`stufe4/zeitmittel/` entscheidet sie nichts mehr, falls es hält.

## 3. Welche Eigenschaft verhindert Zyklen?

1. **Ansteckung linear in y.** Dann vergleichen sich geometrische Mittel in die eine Richtung (Jensen).
2. **Immunität lässt in einem einzigen Schritt nach.** Dann vergleichen sich in jeder Stadt für sich die Mittel in die andere Richtung, egal wie die Nachbarn anstecken.

Nimmt man eine der beiden weg, gibt es Zyklen: mit φ^q (Abschnitt 2) oder mit 20 Immunstufen (`code/r3_chain.py`). Bei 20 Stufen verletzt der Zyklus genau die zweite Ungleichung, um rund 15 %.

## 4. Angriff auf das eigene Argument

| Programm | Ergebnis |
|---|---|
| `r3_inequality.py`: Lemma symbolisch und auf einem Gitter | hält, zwei falsche Fassungen fallen durch |
| `r3_forced_city.py`: eine Stadt, Ansteckungsstöße so optimiert, dass die Ungleichung möglichst bricht | hält in 6 von 6 Suchen mit deutlichem Abstand; mit 8 Immunstufen in 6 von 6 gebrochen |
| `r3_chain.py`: alle Schritte an 60 simulierten Verläufen | halten |

Ich habe Argument und Programme selbst geschrieben. Eine unabhängige Prüfung ersetzt das nicht.

## Wiederholen

Python 3 mit numpy, scipy, sympy, `OPENBLAS_NUM_THREADS=1`, in `code/`: `python r3_inequality.py`, `python r3_forced_city.py`, `python r3_chain.py`,
`python r3_cycles.py control`, `python r3_cycles.py sweep`. Je unter einer Minute. Ausgaben in `results/`.
