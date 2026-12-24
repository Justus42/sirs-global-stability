# Prüfung: Geimpfte Neugeborene und Einschleppung zusammen mit Todesfällen

24.12.2026, Prüfer: Claude Opus 5.6 (KI), eigene Sitzung, am Text nicht beteiligt.
**Letzter Stand:** `netzsatz-reisende/TODESFAELLE.md` aus dem Projektordner, sha256 `4877ea91bf2a7dad31a3cc452d027a846c647938ce7df90887d2a8c92a8612e2`, geänderte Stellen nachgelesen in Abschnitt 7: **alle fünf Befunde erledigt, keine neuen.**
**Zuerst geprüfter Stand:** dieselbe Datei, sha256 `42ff3a0d4f62e218e36f190979eb3fe626b5687f2eb5d46047025539be6cb034`. Abschnitte 1 bis 6 gelten für diesen Stand.
Grundlage: **[B]** = `netzsatz-todesfaelle/B/SATZ.md`, sha256 `66593c24…`, geprüft in `netzsatz-todesfaelle.md`. Lean-Aussage: `netzsatz-todesfaelle/lean/Statement.lean`, sha256 `36fd3170…`, und `ThresholdLaw` aus `lean/SIRS/Demography/Statement.lean`.
Eigene Programme und Ausgaben: `code/netzsatz-todesfaelle-neugeborene/`, `sh run_all.sh`, etwa eine Minute. Zeichen wie im geprüften Text.

## 1. Urteil

> Im Modell mit Todesfällen aus [B] darf zusätzlich in jeder Stadt ein Anteil p_i der Neugeborenen geimpft sein, solange δ + μ(1 − p) > 0 ist. (A), (B) und (C) bleiben gleich, und alle Aussagen von [B] gelten weiter.

| Gegenstand | Urteil |
|---|---|
| **Geimpfte Neugeborene** (Abschnitt 2) | **bestanden.** Die Umrechnung ist exakt, die Lücke bei Starts mit Z < 0 lässt sich schließen (Abschnitt 3) |
| **Änderungen an der Lean-Aussage** (Abschnitt 3 dort) | **sagen dasselbe wie der Satz**, dazu die Stabilität ohne Infektion, die im Handtext fehlt (Befund 1). Nur gelesen, nicht kompiliert |
| Beweisweg für Lean (größere Zustandsmenge) | **richtig** |
| **Einschleppung** (Abschnitt 4 dort) | **nur eingeschätzt: trägt voraussichtlich**, ist aber noch kein ausgeführter Beweis |
| Gegenbeispiel | keines gefunden |

**Status bleibt: behauptet.** Kein Lean, kein Mathematiker, Prüfer und Verfasser sind dasselbe Modell. Fällt [B], fällt auch dieser Zusatz.

## 2. Befunde, nach Schwere

**Schwer: keine. Mittel: keine.**

1. **Klein (Abschnitt 2 und 3): Die Lean-Aussage verlangt mehr, als der Text begründet.** `ThresholdLaw` enthält auch, dass der Zustand ohne Infektion bei R0 ≤ 1 **stabil** ist und bei R0 > 1 nicht. Der Text nennt die Stabilität nur als Arbeit für Lean. Sie gilt, auch für p > 0, Begründung in Abschnitt 4.
2. **Klein (Abschnitt 2, „Einzige Lücke“): zu knapp.** Es fehlen drei Halbsätze: dass alles beschränkt bleibt, wenn Z < 0 und η > 0 ist, dass Punkt 2 in [B], Abschnitt 9, den Verlauf selbst benutzt und nicht nur Ω, und was bei R0 ≤ 1 mit ν = 0 < η gilt. Alle drei stimmen, siehe Abschnitt 3.
3. **Klein (Abschnitt 1, Punkt 4, und Abschnitt 4): „die Infektion bleibt immer“ gilt nur, wenn der Druck von außen nicht überall null ist.** Ziehen nur Infizierte zu, die niemanden mehr anstecken (ε^a = 0 und W^I = 0), dann ist h = 0 und es gibt doch eine Schwelle. Die Formel für den Druck fehlt: h_i + Σ_j(W^A_ij a_m,j + W^I_ij y_m,j).
4. **Klein (Abschnitt 3): Texte in `Statement.lean` mitändern.** Dort steht „People are born susceptible“, und in der Formel für x' im Kopf fehlt p.
5. **Klein (`simulate_deaths.py`): Ungültige Zahlen fielen nicht auf.** Der Vergleich `d > 1e-5` ist bei „nan“ falsch, ein abgebrochener zweiter oder dritter Lauf zählte also als gleiches Ende. Meine eigenen Läufe zählen das mit und finden keinen solchen Fall.

## 3. Geimpfte Neugeborene, Schritt für Schritt

- **Umrechnung: exakt** (`exact_newborns.py`). Alle Raten bleiben, aus W_ij wird W_ij σ_j. σe₀ = δ + (1 − p)(μ + η), also σ > 0 genau unter der genannten Bedingung, auch bei p = 1 und δ > 0. Bei μ = 0 ist σ = 1 und p ohne Wirkung.
- **Bedingungen.** (A), (B), (C) enthalten nur Raten, die gleich bleiben. (B) mit η > 0 und p > 0 ist erlaubt, weil ν = 0 bleibt. Städte nach (A) haben danach wieder die Größe 1.
- **R0.** x₀ = σ · x₀(p = 0), die Matrix geht mit den Faktoren σ_i/σ_j in eine ähnliche über.
- **Warum die alte Umrechnung nicht geht.** In der Gleichung für z bleibt der Fehler μp(1 − x − a − y − z). Er ist nur bei fester Größe 1 null.
- **Starts mit Z < 0.** Es ist Z ≥ −|Z(0)|e^(−e₀t). *Beschränkt:* In die Gleichung für die Summe geht höchstens das abklingende Glied η|Z(0)|e^(−e₀t) zusätzlich ein. *Punkt 2 in [B]:* Gehen alle a_i gegen null, dann geht x gegen X, das folgt aus einer linearen stabilen Gleichung und braucht kein Vorzeichen von Z. *Danach* spielt alles auf vollen Verläufen in Ω, dort ist Z ≥ 0. *Lokale Stabilität:* gilt in einer vollen Umgebung des Gleichgewichts.
- **R0 ≤ 1.** Auf Ω ist Z ≥ 0 und x ≤ X, bei ν = 0, bei η = 0 und bei δ = 0. Mehr benutzt der Beweis nicht.

## 4. Lean-Aussage

- `field`, `x₀`, `diseaseFree` und die Bedingung `0 < δ + μ(1 − p)` entsprechen dem Satz. Exakt nachgerechnet: Der angegebene Zustand ist ein Gleichgewicht, auch im Zweig μ = 0, und p = 0 gibt die jetzige Aussage. `nextGen` benutzt x₀ und braucht deshalb keine Änderung.
- `admissible` (z ≥ 0) heißt in den neuen Größen Z ≥ −z_m/σ. Das ist genau die Lücke aus Abschnitt 3.
- **Größere Zustandsmenge.** ζ = μp/(e₀ − p(μ + η)) stimmt, μ − δζ = μ(1 − p)e₀/(e₀ − p(μ + η)) ≥ 0, und die Menge wird nicht verlassen.
- **Stabilität ohne Infektion bei R0 ≤ 1**, auch für p > 0 (eigene Begründung, kurz): Bei einem Start im Abstand d ist x_i ≤ X_i + Cd·e^(−ct), das folgt bei ν = 0, η = 0 und δ = 0 jeweils aus linearen Ungleichungen. Für die gewichtete Summe V der Infizierten ist dann V' ≤ C'd·e^(−ct)·V, also V(t) ≤ V(0)e^(C'd/c). V bleibt klein, damit a, dann y, dann x und z.
- **Nicht stabil bei R0 > 1:** Starts mit wenigen Infizierten beliebig nahe am Zustand ohne Infektion laufen ins andere Gleichgewicht.

## 5. Einschleppung: Einschätzung

Der Weg trägt voraussichtlich. Nachgerechnet habe ich die Verschiebung um a_m, y_m, z_m und die Zerlegung von V_inf' (beides exakt). Mit den Gewichten aus `netzsatz-reisende/SATZ.md`, Satz B, Schritt 2, bleibt tatsächlich das Glied −Σh(e_i) übrig, und (1) aus [B] gilt je Stadt für beliebiges J. Auch Eindeutigkeit und Aussage L gehen mit f* + h durch, weil die Gewichte im Mittel dann höchstens 1 ergeben.
Für einen Beweis fehlen: Befund 3, die Starts mit a < a_m, y < y_m oder z < z_m (geht über Ω wie in Abschnitt 3) und ein zusammenhängender Text mit allen Voraussetzungen, auch für geschlossene Städte.
Die Empfehlung, das in Lean getrennt zu halten, ist richtig: Es ist ein anderer Satz.

## 6. Eigene Simulationen

Gleitkommarechnung, also Hinweis und kein Beleg (`sim_newborns.py`).

| | Netze | am Ende woanders als berechnet |
|---|---|---|
| R0 > 1, 1 bis 4 Städte nach (A), (B), (C), gemischt | 2.660 | 0 |
| R0 < 1 | 697 | 0 |
| Kontrolle: zweites Stadium steckt nicht an, Start nur dort | 2.152 | 2.152 |

Darunter 3.153 Netze mit Starts unter z_m, 1.331 mit p = 1 in einer Stadt und 1.305 mit einer Stadt nach (B) mit η > 0 und p > 0. R0 = 1 und die Einschleppung habe ich nicht simuliert.

## 7. Nachgelesen: Stand `4877ea91…`

Nur die geänderten Stellen.

- **Befund 1 erledigt.** Die Stabilität ohne Infektion steht jetzt in Abschnitt 2 dort und stimmt. Sie ist vom Prüfer übernommen (Abschnitt 4 hier), also **nicht unabhängig geprüft**: Nur Verfasser und Prüfer haben sie gelesen, die Lean-Fassung muss sie ohnehin beweisen.
- **Befund 2 erledigt.** Alle Halbsätze zu Z < 0 stehen da und stimmen.
- **Befund 3 erledigt.** Die Formel für h° ist exakt, auch mit festem Druck h und infizierten Zuziehenden zugleich (`exact_import.py`, zwei Städte, Kontrolle ohne den Zusatz schlägt fehl). Der Fall h° = 0 ist genannt.
- **Befund 4 erledigt** im Text dieser Datei. Ob `Statement.lean` selbst geändert ist, habe ich nicht geprüft.
- **Befund 5 erledigt.** Abgebrochene Läufe und ungültige Zahlen zählen jetzt als Abweichung. Die Zahlen im Text (48, 88, 79, zusammen 215) passen zu den Ausgaben, Seed 1 nachgerechnet, gleiches Ergebnis.
- Ausschluss von p = 1 bei δ = 0: richtig und jetzt schon in Abschnitt 1 genannt.

Das Urteil zu den Neugeborenen bleibt: bestanden. **Einschleppung bleibt nur eingeschätzt**, Gewichte und Aussage L mit h sind weiter nicht ausgeführt.

**Stand `c645cfddc7ec89fed0ea930213292dde90c13a10ef17f504f2c8f744b38b003a`:** Gegenüber `4877ea91…` sind nur zwei Angaben zur Prüfung geändert (im Kopf und in Abschnitt 2 dort), beide stimmen. Am Inhalt nichts, das Urteil gilt auch dafür.
