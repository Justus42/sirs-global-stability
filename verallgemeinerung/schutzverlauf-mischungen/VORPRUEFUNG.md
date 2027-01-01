# Vorprüfung: Lohnt sich der Satz zu gemischten Schutzdauern für Eintrag 4?

1.1.2027, Claude Opus 5.6 (KI), Auftrag von Justus („1., 3. und 4. bitte parallel prüfen“, hier Punkt 3). Bezeichnungen wie in `SATZ.md`. Alles Neue hier ist **gerechnet oder geschätzt, nicht bewiesen**, und kein Teil eines Beweises. Eine andere Sitzung hat die erste Fassung gelesen und die Formeln und Zahlen mit eigenem Programm nachgerechnet, ihre Änderungswünsche sind eingearbeitet. Keine neue Literatursuche, Neuheit nicht behauptet.

*Nachtrag 1.1.2027:* Die hier geplante Ausweitung bis R0 = 10 ist als Handbeweis ausgeschrieben (`ERWEITERUNG.md`, Status behauptet), mit einer rationalen Hilfsfunktion statt ln und mit etwas kleinerem Λ bei R0 = 4, 5 und 7 als in der Tabelle unten.

## Ergebnis

1. **Die Grenze R0 = 3 liegt nach der Rechnung am Beweisweg**, solange man eine strengere Bedingung an die längste Gruppe hinnimmt. Mit einem zusätzlichen Vorfaktor in der Größe N hält die nötige Ungleichung in der Rechnung bis R0 = 10, mit kleinerem Λ. Ob Satz 1 mit Λ = 8 auch über R0 = 3 hinaus gilt, sagt das nicht.
2. **Kein Gegenbeispiel**, weder mit noch ohne die Bedingungen (Suchen: `SATZ.md` Abschnitt 6). Das ist kein Beweis.
3. **Lean ist machbar.** Etwa 1 400 Zeilen liegen schon für eine weite Klasse von Schutzdauern vor (Abschnitt 3), geschätzt 1 200 bis 1 900 kommen dazu. Die aufwendigste Rechnung (Lemma 5) schrumpft auf eine Ungleichung mit einer Veränderlichen.
4. **Empfehlung:** Ja, der Satz lohnt sich, aber erst in der stärkeren Fassung. Reihenfolge: Handbeweis bis R0 = 10 versuchen, von anderer Sitzung lesen lassen, dann ein einziges Mal Lean. Gelingt die stärkere Fassung nicht, bleibt Satz 1 bis R0 = 3 (Status behauptet, von anderer Sitzung gelesen).

## 1. Bedingungen lockern

Mit κ = 1/(1 + β/5) (eine Konstante, weil β eine ist) setze

```
N_κ = κβ∫ln u_γ·(v−u_γ)dπ + β∫(1/γ)(u_γ−1)(v−u_γ)dπ − βG(v−u) ,      ⟨N_κ⟩ = 0 wie in SATZ.md .
```

Dann ist, mit derselben Rechnung wie für (4),

```
ln s − u(1−1/s) − N_κ = u(s−1)²/s − a(s) + κβ∫[v·a(u_γ)+b(u_γ)]dπ + β∫(1/γ)(u_γ−1)²dπ + (1−κ)β(v−1)(u−1) .     (4κ)
```

Jensen und Cauchy-Schwarz wie in `SATZ.md` Abschnitt 3 geben als untere Schranke eine Funktion von nur vier Größen (β, s, c = βv, u), mit X = R0 − 1 und βG = 1 − s + β − c:

```
u(s−1)²/s − a(s) + κ(c·a(u) + β·b(u)) + (βG)²/(X−β) + (1−κ)(c−β)(u−1) ,     wobei (Λ) gibt:  u ≥ (1+X−s−c)/(ΛX−β) .   (a)
```

Ist (a) ≥ 0 und nur im Gleichgewicht 0, folgt Satz 1 wie bisher. **Gerechnet** (Gleitkomma, `extend_check.py`) hält (a) für:

| R0 bis | 3 (Satz 1: behauptet, gelesen) | 4 | 5 | 7 | 10 |
|---|---|---|---|---|---|
| Λ | 8 | 5 | 3,75 | 2,75 | 2 |
| sicher erfüllt, wenn in der längsten Gruppe mindestens | 1 von 8 | 1 von 5 | 27 % | 37 % | die Hälfte |

- **„R0 bis“:** In (a) steht für X der wirkliche Wert 1/ρ − 1. Die Schranke an u wird für s + c > 1 bei kleinerem X schwächer, kleinere R0 folgen also nicht von selbst. Gerechnet wurde deshalb auch an neun Werten von X zwischen 2 und dem Höchstwert, der kleinste Wert lag jedes Mal beim größten X. Für X ≤ 2 greift Satz 1. Ein Beweis muss das eigens behandeln.
- **Grenze dieses Weges:** Λ höchstens etwa 5,2 / 3,9 / 2,8 / 2,1 bei R0 = 4 / 5 / 7 / 10 (das Raster in `extend_check.py` liegt bis zu 0,1 darüber). Bei R0 = 20 scheitert β/5 für jedes Λ, mit κ = 1/(1 + 0,16β) bleiben etwa 1,3. Die Kontrollen knapp über den Grenzen schlagen wie erwartet fehl.
- **Ohne Vorfaktor** (κ = 1) endet der Weg schon bei R0 ≈ 3,76, gleich welches Λ: bei v = 0, s = R0, u ≈ 0,48 und sehr kurzem zusätzlichem Schutz wird die rechte Seite von (4) negativ. Die frühere Bemerkung „R0 bis 4 scheint noch zu gehen“ war falsch, das Raster in `reach.py` hat diese Stelle verfehlt. In `SATZ.md` und `BERICHT.md` berichtigt. Satz 1 und sein Beweis sind nicht betroffen.
- **Was offen bleibt:** sehr seltene Gruppen mit sehr langem Schutz (etwa 1 Prozent Krankheitstote bei R0 = 3), Mischungen ohne längste Gruppe, mehrere Städte. Dafür hilft der Vorfaktor nicht.

## 2. Lemma 5 wird einfacher

(6) ist, mit s malgenommen, quadratisch in x. Es genügt deshalb eine Ungleichung in s allein (d = 1 − s, L = −ln s):

```
(sL − d/Λ)² < 4·s·b(s)·(s + d/Λ)/X     überall, wo sL > d/Λ ist .                                        (b)
```

Gerechnet hält (b) für alle vier Paare aus Satz 1: Links durch rechts ist höchstens 0,960 / 0,901 / 0,993 / 0,910 für (2, 8), (1, 20), (1/2, 80), (1/4, 300). Ersetzt man −ln s durch die obere Schranke n(1−t)(1+5t)/(t(2+t)) mit t = s^{1/(2n)}, hält (b) auch noch, für (2, 8) mit n = 1, für (1, 20) mit n = 2, für die beiden anderen mit n = 4 (dann höchstens 0,977 / 0,911 / 0,998 / 0,922). Bei (1/2, 80) ist es also sehr knapp, dort würde ein etwas kleineres Λ den Beweis erleichtern. Nach dem Ersetzen ist (b) je Paar eine Polynomungleichung in einer Veränderlichen, statt bis zu 19 Rechtecken mit Graden bis etwa 300. Sie gilt aber nur, wo sL > d/Λ ist, für s → 0 ist sie ohne diese Bedingung falsch. Die Grenze dieses Bereichs braucht deshalb einen eigenen Schritt. Exakt nachgerechnet ist das alles noch nicht.

## 3. Was in Lean schon da ist

Gelesen auf `main` (Stand 4c9d7a6), nichts gebaut.

| Baustein | Datei | Zustand |
|---|---|---|
| Schutzdauer als Verteilung mit Dichte (`Law`), Existenz, Infektion bleibt, Einpendeln von S und dann von F | `GammaProtection/Law, Existence, Core, Convergence` (zusammen 1 365 Zeilen) | für jede Verteilung mit `Law`, das heißt mit positiver stetiger Dichte und exponentiellem Abfall. Endliche Mischungen gehören dazu. Unverändert nutzbar |
| Schnittstelle `Gap` in `Core` | dort | genau hier wird (4) eingesetzt |
| Übergang von der Aussage zu diesen Sätzen | `GammaProtection/Bridge, Main` | nur für die Gammaform, muss übertragen werden |
| Zwei Stufen mit festen Raten, mit Geburten und Todesfällen | `InfectionAge` | Vorlage für jede einzelne Gruppe |

**Neu, geschätzte Zeilen** (endlich viele Gruppen statt beliebigem π, das genügt für alle Beispiele):

| Teil | Zeilen |
|---|---|
| Aussage samt Kontrollen | 150 bis 250 |
| Mischung erfüllt `Law` | 150 bis 250 |
| Übergang und Hauptsatz | 250 bis 350 |
| N und (4), Einsetzen in `Gap` | 300 bis 450 |
| Lemma 4 mit endlichen Summen | 250 bis 350 |
| Lemma 5 in Form (b), Lemma 6 | 100 bis 250 |
| **Summe** | **1 200 bis 1 900** |
| zusätzlich Folgerung 3 (Krankheitstote, Geburten, Todesfälle als eigenes Modell) | 300 bis 600 |
| zusätzlich R0 bis 10 | erst nach einem Handbeweis schätzbar |

Zum Vergleich: `GammaProtection` hat zusammen rund 3 700 Zeilen. Die Schätzung stützt sich auf solche Vergleiche, nicht auf einen Probelauf. Krankheitstote brauchen Folgerung 3: Ohne sie spricht der Lean-Satz nur über verschieden lange und lebenslange Schutzdauern.

## 4. Lohnt es sich für Eintrag 4?

**Dafür:** Menschen sind nach einer Infektion verschieden lang geschützt, manche dauerhaft, manche sterben. Der bisherige Inhalt (zwei Stufen, Gammaform) erfasst das nicht. Die Folgerung ist in einem Satz sagbar (Status behauptet): Bei R0 bis 3 entstehen aus der Dynamik allein keine Dauerwellen, gleich wie die Ansteckungskraft verläuft, solange mindestens 1 von 8 Angesteckten in der am längsten geschützten Gruppe landet.

**Dagegen:** Die Bedingung an die längste Gruppe ist technisch und schließt gerade seltene Krankheitstote bei größerem R0 aus. Bei gleich bleibender Ansteckungskraft ist mehr bekannt (`SATZ.md` Abschnitt 1). Die Tage bis zur Einreichung werden mehr: Aussage, Beweis und Text müssten neu gelesen werden.

Der Satz ist eine Ergänzung, der Eintrag steht auch ohne ihn.
