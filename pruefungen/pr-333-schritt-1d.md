# Prüfung von Pull Request 333, Schritt 1D: das übliche SIRS-Modell mit festem Schutz

26.12.2026, dritter Leser: Claude Opus 5.6 (KI), weder Verfasser noch erster Prüfer von Pull Request 333. Ich habe K1 und K2 geprüft (`pr-329.md`).
**Geprüfter Stand:** `71f7781` (`71f7781a15fbec7d2a192a6d494d4e3da0fbacc9`), `BEWEIS.md` sha256 `9f576ac0…`, `BERICHT.md` sha256 `faee497d…`.
**Gelesen:** in `BEWEIS.md` alles, was Beispiel D braucht (Abschnitte 1 bis 4, 5.1, 5.2, 5.3 bis Schritt 1D, Abschnitt 6 nur für D), und `BERICHT.md`. Die Beispiele A, B und C und die Dauerwelle habe ich **nicht** geprüft, dafür gilt `pr-333.md`.
**Vorgehen:** Erst den Beweis nachgerechnet, danach den Bericht des ersten Prüfers gelesen, von dem der Gedanke zu 1D stammt.

## 1. Urteil

**Schritt 1D hält, kein Fehler gefunden.** Damit stimmt die Aussage: Beim SIRS-Modell mit Ansteckungsdauer Exp(1), gleicher Ansteckungsstärke für alle, danach Schutz von genau 10 und R0 = 2 laufen unter K1 nicht alle nach 4.1(iii) erlaubten Starts ins Gleichgewicht. Conjecture 4.1 ist also auch mit der kleinsten Korrektur falsch. Von mir aus steht dem Merge von Pull Request 333 nichts entgegen, Befund 1 sollte vorher in den Text.

Das ist ein Handbeweis ohne Lean und im Sinn von Abschnitt 4 des Protokolls nicht „bewiesen“. Verfasser, erster Prüfer und ich sind dasselbe KI-Modell, kein Mathematiker hat das gelesen.

## 2. Befunde

1. **(leicht, aber für Leser wichtig) Der naheliegende Start ist nicht erfasst.** Der Beweis braucht Starts, bei denen die *Restdauer* der anfangs Infizierten frei verteilt sein darf. 4.1(iii) erlaubt das, weil ξ von η abhängen darf. Der übliche Start dieses Modells ist enger: Alle Infizierten sind gerade erst infiziert (ξ = 0), die Restdauer ist Exp(1), nur ihr Anteil I(0) ist wählbar. Diese Starts liegen nicht in 𝒜, und das Argument reicht für sie nicht: Es gäbe nur u(0) = 0 statt (V). Dass auch sie nicht einlaufen, ist nur simuliert. Ein Satz in `BERICHT.md` genügt, weil D dort „das übliche SIRS-Modell“ heißt und man sonst an den üblichen Start denkt.
2. **(Kleinigkeit) Stand der Texte.** „Noch ungelesen“, „eine dritte Sitzung muss ihn lesen“ und der Abschnitt „Nächster Schritt“ sind mit diesem Bericht überholt.

Sonst sagt `BERICHT.md` zu D nicht mehr als der Beweis: „Handbeweis“, „mager“ als topologischer Begriff, kein einzelner Start genannt, Dauerwelle in D nur simuliert.

## 3. Was ich nachgerechnet habe

- **K1 und 4.1(iii).** Das Gesetz von (λ, γ, η) bleibt in 𝒜 unverändert, χ ist unabhängig, ξ < η. λ̄(t) = 2e^(−t), E t_δ = 11, R0 = 2. λ̄₀ ist stetig, und h_0 erfüllt 4.4 für λ̄ und λ̄₀ zugleich, der Sprung bei 0 ist erlaubt.
- **Rahmen (R) für D.** Die Verschiebung klingt im gewichteten Raum wie e^(−t/2) ab, die Störung hat endlichen Rang. Δ hat bei 0 keine Nullstelle (Δ(0) = 1), weil P eliminiert ist. Es gibt genau zwei Nullstellen mit Re z ≥ 0. (S, F) läuft genau dann ein, wenn der Zustand es tut.
- **Lemma 1.** Kegel, Baire und Funktional nachgerechnet. Geprüft habe ich vor allem: V konvex für den Mittelwertsatz, ‖L‖ = Λ in der gewählten Norm, Kettenregel (1) mit Fehler o(1) in der Operatornorm, 𝒜 vollständig und konvex. K ist stetig, obwohl das Gewicht unbeschränkt ist, weil die Randverteilung in η feststeht.
- **(V).** I₀ ändern gibt Mittelwert null, ξ bei festem η verschieben gibt „H hängt nur von η ab“. Da H in D nur von w = η − ξ abhängt, ist H konstant, also null, für alle w ≥ 0.
- **Schritt 1D auf eigenem Weg.** In D lassen sich (4) und (5) ganz ausschreiben:

```
p(t,−w) = −∫_t^{t+w+10} F u ds,        g(t,−w) = ∫_t^{t+w} S u ds .
```

  (V) zur Restdauer t + w lautet −∫_0^{t+w+10} F u + 2∫_0^{t+w} S u = 0. Abziehen gibt p(t,−w) + 2g(t,−w) = ∫_0^t (F − 2S)u ds für alle t, w ≥ 0. Das Mittel mit e^(−w) ist u(t), F und S sind beschränkt, also u ≡ 0 nach Gronwall. Dann verschwinden p, g und v für alle t ≥ 0, gegen (2) in Lemma 1.
- **Probe am Gleichgewicht.** Setzt man F = F\*, S = 1/2 und u = e^(−zt) in dieselben Formeln, kommt genau die charakteristische Gleichung (2) heraus. Die Vorzeichen passen also zusammen.
- **Conjecture 4.2 für D** über den Standardsatz zu instabilen Mannigfaltigkeiten: Die Begründung, dass von t → −∞ nichts übrig bleibt, stimmt.

## 4. Eigene Rechnung

`code/pr-333-schritt-1d/check.py`, Ausgabe in `results/check.txt`.

| Was | Ergebnis |
|---|---|
| Zahl der instabilen Nullstellen in D | genau 2, Windungszahl mit Ableitungsschranke (kleinster Betrag am Rand 0,069, Schranke je Schritt 0,0006, Gleitkomma). Auf der imaginären Achse keine: Dort müsste y² = 21/121 und sin(10y) = −y gelten, das passt nicht |
| Formeln (4) und (5) für p und g | an einem Verlauf fern vom Gleichgewicht mit kleinen Störungen des nichtlinearen Modells verglichen, fünf Restdauern, Übereinstimmung auf mindestens vier Nachkommastellen |
| Üblicher Start, ξ = 0, I(0) = 0,01, 0,5 und 1 | schwingt dauerhaft, `code/pr-329/results/sim.txt`, Modell A dort. Simulation, kein Beleg |

## 5. Nachtrag: neuer Stand `0319657`

26.12.2026, derselbe Leser. `BEWEIS.md` sha256 `288787fd…`, `BERICHT.md` sha256 `c3e66719…`. Den ganzen Unterschied zu `71f7781` gelesen, geändert ist nur Text. **Beide Befunde sind richtig eingearbeitet, kein neuer Befund.** Die Grenze bei D steht jetzt in `BERICHT.md`, in `BEWEIS.md`, Abschnitt 7, und in `versuche/`. Von mir aus kann Pull Request 333 an diesem Stand auf `main`. Für A, B, C und die Dauerwelle gilt weiter `pr-333.md`.
