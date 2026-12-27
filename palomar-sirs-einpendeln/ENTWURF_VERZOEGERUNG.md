# Entwurf: Folgerung zur Frage von Enatsu, Nakata und Muroya (2012)

> **OFFEN, noch nicht im Eintrag.** Stand 27.12.2026, Claude Opus 5.6 (KI). Die Lean-Aussage liegt vor und wird gelesen, der Beweis fehlt noch. Justus hat am 27.12.2026 entschieden, dass die Folgerung hineinkommt. Die Texte unten gelten erst, wenn Aussage und Beweis geprüft sind, und werden dann an die Lean-Aussage angepasst. Danach diese Datei löschen.

Grundlage: `literatur/2026-12-27_schwankung-saettigung-neuheit.md`, Abschnitt 5.

## Worum es geht

SIRS mit fester Verzögerung h: Neue Ansteckungen hängen davon ab, wie viele Menschen vor der Zeit h infiziert waren, mit Sättigung G(I) = I/(1 + αI). Für kleine und für große Raten des Schutzverlusts war das Einpendeln 2012 bewiesen, für den Fall, dass beide Bedingungen verletzt sind, ließen die Autoren es offen (Acta Math. Sci. 32, Ende von Abschnitt 6).

**Die Frage ist damit nicht beantwortet, nur ein Teil davon.** Das Original meint alle Starts und globale asymptotische Stabilität. Unsere Folgerung gilt nur für Starts mit der Bevölkerungsgröße im Gleichgewicht (B/μ) und sagt nur, dass jeder Verlauf mit Infektion ins Gleichgewicht läuft. Dass Verläufe nahe am Gleichgewicht auch nahe bleiben, steht nicht in Lean.

## EXPLAINER, Abschnitt „The answer“, nach dem Absatz zur Vorsicht

> **A model with a fixed delay is covered as well.** In a model of Enatsu, Nakata and Muroya (2012) new infections depend on the number of infected people a fixed time earlier, with saturation. For *R₀ > 1* they proved that it settles if protection is lost quickly enough or slowly enough, and left open the case in which neither of their conditions holds. We treat part of that case. If the population has its equilibrium size from the beginning, our theorem on caution implies that every course with infection in the start tends to the equilibrium with infection, for every positive rate of losing protection. The question of the paper is wider: it concerns starts with any population size. So this does not answer it in full. We do not know whether others have shown our part before.

## EXPLAINER, Abschnitt „What others have proved“, bei „Saturation“

> In 2014 Enatsu and Nakata proved local stability in this class of models for all rates, that is, small disturbances die out. They described the global question as unresolved, even without saturation. We found no later paper that settles it, but our search was limited: we looked through the titles of the citing papers listed by Semantic Scholar, and we have not read some papers that may be relevant (Tang, Teng and Abdurahman 2016; Kaddar and others 2016; Bai and Mu 2018; Peng and Yang 2020).

## EXPLAINER, Abschnitt „What is not covered“

> - For the model with a fixed delay: a population that starts with another size, delays that vary from person to person, and the statement that courses that start near the equilibrium stay near it.

## Kurzfassung, unter Punkt 1

> - Als Folgerung ist auch ein Modell mit fester Verzögerung erfasst. Enatsu, Nakata und Muroya bewiesen 2012 das Einpendeln, wenn der Schutz schnell genug oder langsam genug verloren geht, und ließen den übrigen Fall offen. Davon behandeln wir nur einen Teil: Die Bevölkerung muss von Anfang an ihre Gleichgewichtsgröße haben. Ihre Frage gilt für alle Anfangsgrößen und ist damit nicht vollständig beantwortet. Ob andere das schon gezeigt haben, wissen wir nicht.

## Abstract, ein Satz am Ende von Punkt 1

> This includes part of a case left open by Enatsu, Nakata and Muroya (2012) for a model with a fixed delay and saturation: we treat only populations that have their equilibrium size from the beginning.

Deutsch:

> Das schließt einen Teil eines Falls ein, den Enatsu, Nakata und Muroya (2012) für ein Modell mit fester Verzögerung und Sättigung offenließen: Wir behandeln nur Bevölkerungen, die von Anfang an ihre Gleichgewichtsgröße haben.

Der Abstract ist sonst fertig (`f2c790c`). Titel und Abstract gehen erst mit diesem Satz an Justus.

## Zusätzliche Quellen

- Enatsu, Nakata 2014, Math. Biosci. Eng. 11, 785–805, 10.3934/mbe.2014.11.785. Gelesen.
- Nur nach Titel oder Kurzfassung bekannt: Tang, Teng, Abdurahman 2016, 10.1007/s40840-016-0315-5; Kaddar u. a. 2016, 10.1007/s12591-016-0313-y; Bai, Mu 2018, 10.11948/2018.402.
- Peng, Yang 2020 steht schon im Eintrag.

## Nicht schreiben

- Die offene Frage sei beantwortet oder gelöst. Es ist nur ein Teil. Auch nicht „global asymptotisch stabil“ für unsere Folgerung.
- α = 1,1 und δ = 0,003 als Beispiel für den offenen Fall. Der Punkt fällt vermutlich schon unter Folgerung 6.1 des Originals. Ein Zahlenbeispiel erst nennen, wenn der Leser eines bestätigt hat. `BothFailExample` nimmt α = 0,1 und δ = 0,03, noch ungeprüft.
- „Wir lösen eine offene Frage“ oder „die Frage war bis heute offen“. Belegt ist nur, dass die Autoren sie 2012 und 2014 so nannten.
- Die Folgerung ohne den Zusatz zur Bevölkerungsgröße.
- Etwas über verteilte Verzögerungen. Dort hat die Ansteckung im Allgemeinen eine andere Form als in unserem Satz.

## Nach der Prüfung zu tun

- [ ] Wortlaut mit der Lean-Aussage vergleichen: Parameter, Starts, Bereich der Raten, Form der Sättigung.
- [ ] Satz in Challenge, Solution, Vergleichsdatei und `alignment`, dazu `scope`, `fidelity`, `review` und Zahl der Sätze.
- [ ] EXPLAINER, Absatz „Saturation“: „neither result contains the other“ bleibt für verteilte Verzögerungen richtig. Ergänzen, dass die beiden Stellen der Sättigung bei fester Verzögerung zusammenfallen. In `CHECKLISTE.md` den Punkt „Vorsicht“ entsprechend anpassen.
- [ ] Texte oben einfügen, Quellen ergänzen, Gegenlese der geänderten Stellen.
