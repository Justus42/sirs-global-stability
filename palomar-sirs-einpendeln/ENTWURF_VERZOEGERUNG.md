# Entwurf: Folgerung zur Frage von Enatsu, Nakata und Muroya (2012)

> **OFFEN, noch nicht im Eintrag.** Stand 27.12.2026, Claude Opus 5.6 (KI). Der Lean-Beweis fehlt noch, die Aussage wird gerade geschrieben. Justus hat am 27.12.2026 entschieden, dass die Folgerung hineinkommt. Die Texte unten gelten erst, wenn Aussage und Beweis geprüft sind, und werden dann an die Lean-Aussage angepasst. Danach diese Datei löschen.

Grundlage: `literatur/2026-12-27_schwankung-saettigung-neuheit.md`, Abschnitt 5.

## Worum es geht

SIRS mit fester Verzögerung h: Neue Ansteckungen hängen davon ab, wie viele Menschen vor der Zeit h infiziert waren, mit Sättigung G(I) = I/(1 + αI). Für kleine und für große Raten des Schutzverlusts war das Einpendeln 2012 bewiesen, für einen mittleren Bereich nannten die Autoren es offen.

## EXPLAINER, Abschnitt „The answer“, nach dem Absatz zur Vorsicht

> **A model with a fixed delay is covered as well.** In a model of Enatsu, Nakata and Muroya (2012) new infections depend on the number of infected people a fixed time earlier, with saturation. They proved that it settles if protection is lost slowly or quickly, and called the range in between an open problem. For a population that has its equilibrium size from the beginning, our theorem on caution implies that it settles for all these rates if *R₀ > 1* and the start contains infection. We do not know whether others have shown this before.

## EXPLAINER, Abschnitt „What others have proved“, bei „Saturation“

> In 2014 Enatsu and Nakata proved local stability in this class of models for all rates, that is, small disturbances die out. They described the global question as unresolved, even without saturation. We found no later paper that settles it, but our search was limited: we looked through the titles of the citing papers listed by Semantic Scholar, and we have not read some papers that may be relevant (Tang, Teng and Abdurahman 2016; Kaddar and others 2016; Bai and Mu 2018; Peng and Yang 2020).

## EXPLAINER, Abschnitt „What is not covered“

> - For the model with a fixed delay: a population that starts with another size, and delays that vary from person to person.

## Kurzfassung, unter Punkt 1

> - Als Folgerung ist auch ein Modell mit fester Verzögerung erfasst. Dort nannten Enatsu, Nakata und Muroya 2012 das Einpendeln für mittlere Raten des Schutzverlusts eine offene Frage. Unser Satz gilt nur, wenn die Bevölkerung von Anfang an ihre Gleichgewichtsgröße hat. Ob andere das schon gezeigt haben, wissen wir nicht.

## Abstract, ein Satz am Ende von Punkt 1

> This covers a model with a fixed delay and saturation for which Enatsu, Nakata and Muroya (2012) left settling open for some rates, if the population has its equilibrium size from the beginning.

Deutsch:

> Das umfasst ein Modell mit fester Verzögerung und Sättigung, für das Enatsu, Nakata und Muroya (2012) das Einpendeln bei manchen Raten offenließen, wenn die Bevölkerung von Anfang an ihre Gleichgewichtsgröße hat.

Der Abstract ist sonst fertig (`f2c790c`). Titel und Abstract gehen erst mit diesem Satz an Justus.

## Zusätzliche Quellen

- Enatsu, Nakata 2014, Math. Biosci. Eng. 11, 785–805, 10.3934/mbe.2014.11.785. Gelesen.
- Nur nach Titel oder Kurzfassung bekannt: Tang, Teng, Abdurahman 2016, 10.1007/s40840-016-0315-5; Kaddar u. a. 2016, 10.1007/s12591-016-0313-y; Bai, Mu 2018, 10.11948/2018.402.
- Peng, Yang 2020 steht schon im Eintrag.

## Nicht schreiben

- „Wir lösen eine offene Frage“ oder „die Frage war bis heute offen“. Belegt ist nur, dass die Autoren sie 2012 und 2014 so nannten.
- Die Folgerung ohne den Zusatz zur Bevölkerungsgröße.
- Etwas über verteilte Verzögerungen. Dort hat die Ansteckung im Allgemeinen eine andere Form als in unserem Satz.

## Nach der Prüfung zu tun

- [ ] Wortlaut mit der Lean-Aussage vergleichen: Parameter, Starts, Bereich der Raten, Form der Sättigung.
- [ ] Satz in Challenge, Solution, Vergleichsdatei und `alignment`, dazu `scope`, `fidelity`, `review` und Zahl der Sätze.
- [ ] Texte oben einfügen, Quellen ergänzen, Gegenlese der geänderten Stellen.
