# Die Ungleichung (∗) und Vermutung A: was nicht ging

26.12.2026, Claude Opus 5.6 (KI). Was trägt: `verallgemeinerung/schutzverlauf-ungleichung/SATZ.md`.

**Aufgegeben:**

- **(∗) für alle P mit Re P̂ ≥ 0.** Behauptet widerlegt (Satz 1 dort). Schutzdauern nahe den ungeraden Zahlen mit Gewichten qⁿ/n machen S zwischen den Stößen fast zu einer Stufe.
- **(b) ⇒ (a) aus Vermutung A für beliebige Anfangszustände.** Behauptet widerlegt (Satz 2 dort). Für die Starts der Arbeit (nur ganz Empfängliche und gerade Infizierte) ist Vermutung A offen.
- **⟨J ln S⟩ ≤ ⟨J⟩⟨ln S⟩ als Weg zu (∗) für konvexe P.** Falsch, sobald p(0+)·Eζ < 1 ist (`versuche/schutzkurven-ungleichung.md`).

**Umwege beim Beweis der Dauerwelle:**

- *Verlauf Runde für Runde einsperren* (Stoß bleibt schmal, Tal bleibt leer, für alle Zeiten). Scheitert an der Stoßfront: Sie wird vom sehr kleinen F davor gezogen (Fisher-KPP), und ihre Breite ließ sich über unendlich viele Runden nicht einfach beschränken. Eine Schranke mit festem Exponentialgewicht wächst mit.
- *Schauder direkt auf einer Menge schmaler Stöße.* Die Menge bildet sich nicht in sich ab, aus demselben Grund. Abhilfe: Transversalität mit Abschätzungen nur für Fixpunkte.
- *Homotopie mit kleinerem R oder einer Quelle.* Für kleine R fehlt die Schranke für die Front. Abhilfe: Infektionen zum Stoß hin zusammenschieben und R fest lassen.
- *Versatz mit exponentieller Verteilung*, damit F eine gewöhnliche Differentialgleichung löst. Dann müsste ⟨S⟩ < 1/R0 sein, das verbietet Satz 6 aus Runde 15.

**Offen geblieben:**

- **(∗) für konvexe P bei ungleichen Stößen.** Zwischen Stößen ist S konkav, das gibt (∗) nur für gleiche Stöße in gleichem Abstand.
- **(∗) für alle Verteilungen mit einem Gipfel.** Für das gewöhnliche SIRS und Gamma mit Form 1 bis 2 von Hand gezeigt (Status behauptet, `verallgemeinerung/schutzverlauf-sirs/SATZ.md`). Der Weg dort braucht eine Bernstein-Bedingung an 1/f̂. Bei nie steigendem Risiko hat das Fehlerglied das falsche Vorzeichen.
- **Ein nach 4.1(iii) erlaubter Start, der nicht einläuft**, für das Beispiel aus Satz 2.
