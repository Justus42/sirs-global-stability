# Impfung mit zwei Stadien auf mehreren Städten: Wege, die nicht reichen

23.12.2026, Claude Opus 5.6. Der Weg, der ein Stück trägt: `verallgemeinerung/impfung-netz/SATZ.md`, Bezeichnungen von dort (Geburten eingerechnet). Alles hier ist Numerik oder Skizze, die Suchprogramme wurden nicht abgelegt und sind nicht nachprüfbar.

**1. Nur den Verlauf der Empfänglichen benutzen, für alle Raten.** (Z) vergisst, dass a und y positiv sind und dass auch h(j/e) zur Verfügung steht. Bei kleinem P und sehr kleinem ν ist (Z) allein falsch. Für langsame Impfung braucht man also einen
Teil der Reserve h(j/e) aus dem Infektionsteil, wie schon bei Typ I in `infektionsverlauf/SATZ.md`.

**2. (M) mit frei gewähltem C und D.** Mehr als (a) und (b), aber nicht alles: Bei zufälligen Raten blieben je nach Streuung etwa 14 bis 28 % der Städte mit κ < ν < Γ und 6 bis 35 % mit γ < κ, ν < κ übrig. Für ν > Γ und κ < γ sind es nur 1 bis 3 %.
Bei langer Immunität, κ = 0 und α = γ ist das Beste etwa ν = 0,36 δ (lineares Programm), bei α = 10γ etwa 0,11 δ. Bis ν = 0 kommt man so nie.
Der Faktor 2 vor d lässt sich in Lemma 2 nicht auf 1,5 senken (Kontrolle in `lemmas.py`).

**3. Eine feste Funktion S(y, z) je Stadt, Koeffizienten aus einem linearen Programm** (Logarithmen, Entropie- und quadratische Glieder). Meist nur knapp gültige oder nicht konvergierte Lösungen, daraus ist nichts zu schließen. Rein quadratisches S scheitert,
wenn x, a und z zugleich gegen 0 gehen.

**4. Die Funktion aus `vermutung-15-ganz/` je Stadt.** Sie beweist den Fall einer Stadt für alle Raten, nutzt aber J = β x (…) derselben Stadt. Bei Ansteckung von außen ist J frei. Nicht widerlegt, nur kein Weg gefunden.

## Lohnender nächster Schritt: die „Offene Ungleichung“ aus `impfung/SATZ.md`, Abschnitt 7

Sie würde κ < ν ≤ γ unter (ν − κ)(δ + ν) ≤ αν abdecken, also Latenzzeit mit langsamer Impfung in beliebig vielen Städten. Bezeichnungen von dort, für μ = 0 umgeformt:

```
F = ln s − (1 − 1/s)u + h(w) + M[ (w − 1)(1 − v) + (u − 1)(1 − v/u) ] + η(1 − 1/s)(u − ε) ≥ 0 ,     w = 1 + θ(ρ − 1) ,  θ = a*/M ,  M = a* + ŷ*
```

- Numerisch gilt sie bis genau η = min(θ, a*/(a* + z*)) und ist in Ecken scharf. Grobe Abschätzungen einzelner Glieder scheiden damit aus.
- Bei festem η ist F affin in M. Es genügen also die Enden: z* = 0, x* = 0 und ηz* = θ(1 − η)M. **Diese drei Fälle sind nicht ausgeführt.** Die Umformung selbst ist auch nicht unabhängig nachgerechnet.
