# Entwurf: Folgerung zur Frage von Enatsu, Nakata und Muroya (2012)

> **OFFEN, noch nicht im Eintrag.** Stand 27.12.2026, Claude Opus 5.6 (KI). Justus hat am 27.12.2026 entschieden, dass die Folgerung hineinkommt. Die Lean-Aussage für Fassung A ist gelesen („so beweisen“, `pruefungen/schutzverlauf-verzoegerung-lean-aussage/BERICHT.md` auf `main`), ihr Beweis ist noch nicht geprüft. Für Fassung B ist der Beweis in Arbeit, weder fertig noch geprüft. Die Texte gelten erst, wenn Aussage und Beweis geprüft sind. Danach diese Datei löschen.

**Zwei Fassungen, genau eine wird eingefügt:**

- **Fassung A, mit Einschränkung:** Die Bevölkerung hat von Anfang an ihre Gleichgewichtsgröße B/μ.
- **Fassung B, ohne Einschränkung:** beliebige Anfangsgröße. Nur, wenn dieser Beweis fertig und geprüft ist.

Grundlage: `literatur/2026-12-27_schwankung-saettigung-neuheit.md`, Abschnitt 5, und der Prüfbericht.

## Worum es geht

SIRS mit fester Verzögerung h: Neue Ansteckungen hängen davon ab, wie viele Menschen vor der Zeit h infiziert waren, mit Sättigung G(I) = I/(1 + αI). Für genügend schnellen (6.2) und genügend langsamen (6.3) Schutzverlust war das Einpendeln 2012 bewiesen. Den Fall, dass beide Bedingungen verletzt sind, ließen die Autoren offen (Acta Math. Sci. 32, Ende von Abschnitt 6).

Das Original fragt nach globaler asymptotischer Stabilität für alle Starts. Das heißt zweierlei: Jeder Verlauf mit Infektion läuft ins Gleichgewicht, und Verläufe, die nahe daran starten, bleiben nahe. Unsere Folgerung sagt in **beiden** Fassungen nur das Erste. In Fassung A fehlen dazu die Starts mit anderer Bevölkerungsgröße.

## EXPLAINER, Abschnitt „The answer“, nach dem Absatz zur Vorsicht

**Gemeinsamer Anfang:**

> **A model with a fixed delay.** In a model of Enatsu, Nakata and Muroya (2012) new infections depend on the number of infected people a fixed time earlier, with saturation. For *R₀ > 1* they proved that it settles if protection is lost quickly enough or slowly enough, and left open the case in which neither of their conditions holds.

**Fassung A, weiter:**

> We treat part of that case. If the population has its equilibrium size from the beginning, our theorem on caution implies that every course with infection in the start tends to the equilibrium with infection, for every positive rate of losing protection. The question of the paper is wider, since it concerns starts with any population size, so this does not answer it in full.

**Fassung B, weiter:**

> We prove that every course with infection in the start tends to the equilibrium with infection, for every positive rate of losing protection and every population size at the start. This includes the case left open. The paper asks for slightly more, namely that courses that start near the equilibrium also stay near it. We have not proved that part in Lean.

**Gemeinsamer Schluss:**

> An example of the case left open: with *B = 10*, *μ = 0.02*, *β = 0.05*, *γ = 0.077* and *α = 0.1*, in the notation of the paper, their conditions cover rates of losing protection above about 0.0445 and below at most about 0.0044. The rate 0.03 lies in between. These numbers only show that the case occurs, they do not describe a real disease. We do not know whether others have shown our result before.

## EXPLAINER, Abschnitt „What others have proved“, bei „Saturation“ (beide Fassungen)

> In 2014 Enatsu and Nakata proved local stability in this class of models for all rates, that is, small disturbances die out. They described the global question as unresolved, even without saturation. We found no later paper that settles it, but our search was limited: we looked through the titles of the citing papers listed by Semantic Scholar, and we have not read some papers that may be relevant (Tang, Teng and Abdurahman 2016; Kaddar and others 2016; Bai and Mu 2018; Peng and Yang 2020).

## EXPLAINER, Abschnitt „What is not covered“

**Fassung A:**

> - For the model with a fixed delay: a population that starts with another size, delays that vary from person to person, and the statement that courses that start near the equilibrium stay near it.

**Fassung B:**

> - For the model with a fixed delay: delays that vary from person to person, and the statement that courses that start near the equilibrium stay near it.

## Kurzfassung, unter Punkt 1

**Fassung A:**

> - Als Folgerung ist auch ein Teil eines Modells mit fester Verzögerung erfasst. Enatsu, Nakata und Muroya bewiesen 2012 das Einpendeln, wenn der Schutz schnell genug oder langsam genug verloren geht, und ließen den übrigen Fall offen. Davon behandeln wir nur einen Teil: Die Bevölkerung muss von Anfang an ihre Gleichgewichtsgröße haben. Ihre Frage gilt für alle Anfangsgrößen und ist damit nicht vollständig beantwortet. Ob andere unseren Teil schon gezeigt haben, wissen wir nicht.

**Fassung B:**

> - Auch ein Modell mit fester Verzögerung ist erfasst. Enatsu, Nakata und Muroya bewiesen 2012 das Einpendeln, wenn der Schutz schnell genug oder langsam genug verloren geht, und ließen den übrigen Fall offen. Wir zeigen auch dort, dass jeder Verlauf mit Infektion ins Gleichgewicht läuft. Nicht in Lean bewiesen ist, dass Verläufe, die nahe am Gleichgewicht starten, auch nahe bleiben. Danach fragt das Original ebenfalls. Ob andere das schon gezeigt haben, wissen wir nicht.

## Abstract, ein Satz am Ende von Punkt 1

**Fassung A:**

> This includes part of a case left open by Enatsu, Nakata and Muroya (2012) for a model with a fixed delay and saturation: we treat only populations that have their equilibrium size from the beginning.

> Das schließt einen Teil eines Falls ein, den Enatsu, Nakata und Muroya (2012) für ein Modell mit fester Verzögerung und Sättigung offenließen: Wir behandeln nur Bevölkerungen, die von Anfang an ihre Gleichgewichtsgröße haben.

**Fassung B:**

> For a model with a fixed delay and saturation, every course with infection also tends to the equilibrium with infection in the case left open by Enatsu, Nakata and Muroya (2012); that courses starting near it stay near it is not part of our proof.

> In einem Modell mit fester Verzögerung und Sättigung läuft auch in dem Fall, den Enatsu, Nakata und Muroya (2012) offenließen, jeder Verlauf mit Infektion ins Gleichgewicht mit Infektion. Dass Verläufe, die nahe daran starten, nahe bleiben, gehört nicht zu unserem Beweis.

Der Abstract ist sonst fertig (`f2c790c`). Titel und Abstract gehen erst mit diesem Satz an Justus.

## Zahlenbeispiel

Aus dem Prüfbericht, dort in Lean geprüft: B = 10, μ = 0,02, β = 0,05, γ = 0,077, α = 0,1, δ = 0,03, h beliebig. Beide Bedingungen sind verletzt, für jede zulässige Wahl der Konstanten in (6.3). Grenze aus (6.2) 0,0445, δ₂ höchstens 0,0044. R0 wäre hier rund 258, also kein Beispiel für eine echte Krankheit.

## Zusätzliche Quellen

- Enatsu, Nakata 2014, Math. Biosci. Eng. 11, 785–805, 10.3934/mbe.2014.11.785. Gelesen.
- Nur nach Titel oder Kurzfassung bekannt: Tang, Teng, Abdurahman 2016, 10.1007/s40840-016-0315-5; Kaddar u. a. 2016, 10.1007/s12591-016-0313-y; Bai, Mu 2018, 10.11948/2018.402.
- Peng, Yang 2020 steht schon im Eintrag.

## Nicht schreiben, in beiden Fassungen

- Die offene Frage sei beantwortet oder gelöst, oder „die Frage war bis heute offen“. Belegt ist nur, dass die Autoren sie 2012 und 2014 so nannten.
- „Global asymptotisch stabil“ für unsere Folgerung.
- Fassung A ohne den Zusatz zur Bevölkerungsgröße.
- α = 1,1 und δ = 0,003 als Beispiel für den offenen Fall. Dort gilt schon Folgerung 6.1 des Originals (Prüfbericht, Abschnitt 4).
- Etwas über verteilte Verzögerungen. Dort hat die Ansteckung im Allgemeinen eine andere Form als in unserem Satz.

## Nach der Prüfung zu tun

- [ ] Fassung wählen, je nachdem, welcher Beweis geprüft ist. Wortlaut mit der Lean-Aussage vergleichen: Parameter, Starts, Bereich der Raten, Form der Sättigung. In Fassung B auch, ob der Beweis noch aus dem Satz zur Vorsicht folgt.
- [ ] Satz in Challenge, Solution, Vergleichsdatei und `alignment`, dazu `scope`, `fidelity`, `review` und Zahl der Sätze.
- [ ] EXPLAINER, Absatz „Saturation“: „neither result contains the other“ bleibt für verteilte Verzögerungen richtig. Ergänzen, dass die beiden Stellen der Sättigung bei fester Verzögerung zusammenfallen. In `CHECKLISTE.md` den Punkt „Vorsicht“ entsprechend anpassen.
- [ ] Texte oben einfügen, Quellen ergänzen, Gegenlese der geänderten Stellen.
