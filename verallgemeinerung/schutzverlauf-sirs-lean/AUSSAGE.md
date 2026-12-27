# Aussage: Das gewöhnliche SIRS pendelt sich bei jedem Ansteckungsverlauf ein (eine Bevölkerung)

Stand 27.12.2026, Claude Opus 5.6 (KI). Datei: `lean/SIRS/InfectionAge/Statement.lean`. Bisher **nur die Aussage**, kein Beweis in Lean. Handbeweis: `../schutzverlauf-sirs/SATZ.md` (Status behauptet). Neuheit wird nicht behauptet.

## Modell

Eine Bevölkerung der Größe 1. Entweder ohne Geburten und Todesfälle (`m = 0`), oder jeder stirbt mit derselben Rate `m`, und für jeden Todesfall wird ein empfänglicher Mensch geboren.

- **Schutz wie im gewöhnlichen SIRS.** Nach der Ansteckung durchläuft jeder zwei Abschnitte mit exponentiell verteilter Dauer, Raten `c` und `d`. In beiden ist er geschützt, danach auf einen Schlag wieder ganz empfänglich. `y` und `z` sind die Anteile im ersten und zweiten Abschnitt, `1 − y − z` ist der empfängliche Anteil.
- **Ansteckungsverlauf beliebig.** `lam a` ist die mittlere Ansteckungskraft eines Menschen zur Zeit `a` nach seiner Ansteckung, gemittelt über alle, die noch leben, auch über die, die schon wieder empfänglich sind (sie zählen mit 0). Latenz, Spitzen und Sprünge sind erlaubt. Mit dem ersten Abschnitt muss `lam` nichts zu tun haben.
- **Zulässig (`lam_le`):** `lam a ≤ C · stillProtected a`. Dabei ist `stillProtected a` die Wahrscheinlichkeit, zur Zeit `a` noch geschützt zu sein. Das heißt: Die Ansteckungskraft eines Menschen ist beschränkt, und niemand steckt noch an, wenn sein Schutz zu Ende ist.
- **R0** = ∫₀^∞ e^(−ma)·lam(a) da.
- **Ansteckungskraft** `F t` = Beitrag `F₀ t` derer, die vor der Zeit 0 angesteckt wurden, plus die Beiträge aller später Angesteckten.
- **Gleichungen:** y' = (1−y−z)·F − (c+m)·y und z' = c·y − (d+m)·z, als Integralgleichungen geschrieben, weil `F` springen darf.

**Start** (`Start.Valid`): Anteile `y₀, z₀ ≥ 0` mit `y₀ + z₀ ≤ 1`, dazu `F₀ ≥ 0`, messbar, beschränkt, integrierbar und mit Grenzwert 0. Schon Genesene und noch Geschützte sind also erlaubt, auch ein Start ganz ohne Empfängliche. Stecken die anfangs Infizierten höchstens bis zum Ende ihres Schutzes an, sind die Bedingungen an `F₀` von selbst erfüllt (es klingt exponentiell ab).

**Start mit Infektion** (`Start.Infected`): `F₀` ist nicht fast überall 0. Sonst steckt sich nie jemand an.

## Aussagen

Überall gilt `P.Valid` (c, d > 0, m ≥ 0, `lam` messbar, nicht negativ, zulässig).

> **`ExactlyOneCourse`.** Zu jedem Start gibt es genau einen Verlauf für alle Zeiten t ≥ 0. Kein Anteil wird je negativ.

> **`EndemicLevel`.** Ist R0 > 1, gibt es genau ein Gleichgewicht mit Infektion. Der empfängliche Anteil ist dort 1/R0, die Ansteckungskraft (R0 − 1)/T. T ist die mittlere Zeit von der Ansteckung bis zum Ende des Schutzes oder zum Tod.

> **`Settling` (Hauptsatz).** Ist R0 > 1, läuft für jeden zulässigen Ansteckungsverlauf jeder Verlauf, dessen Start Infektion enthält, in dieses Gleichgewicht: beide geschützten Anteile, der empfängliche Anteil und die Ansteckungskraft.

Dazu vier Kontrollen, die zeigen, dass die Definitionen meinen, was sie sollen:

- **`MeanDuration`:** T = (c+d+m)/((c+m)(d+m)) ist wirklich das Integral der Wahrscheinlichkeit, noch zu leben und geschützt zu sein.
- **`ProtectedFraction`:** Der geschützte Anteil y + z ist die Summe aller früher Angesteckten, jeder gewichtet mit der Wahrscheinlichkeit, noch zu leben und geschützt zu sein. Das ist die Gleichung S = 1 − P∗J des Handbeweises samt Anfangstermen.
- **`ConstantCourse`:** War auch die Vergangenheit im Gleichgewicht, bleibt der Verlauf konstant dort.
- **`ExampleTheorem`:** Die Voraussetzungen sind zusammen erfüllbar, zu allen Raten c, d > 0, m ≥ 0 und jedem R0 > 1, auch mit beliebig langer Latenz.

## Unterschiede zum Handbeweis

- **Geburten und Todesfälle** (Folgerung 3) sind über `m` gleich enthalten, aber mit einer Bevölkerung, die von Anfang an genau 1 ist. Der Handbeweis erlaubt auch eine, die sich erst einem festen Wert nähert.
- `lam` muss nur messbar sein. Beschränkte Variation (Fassung K2) wird nicht verlangt.
- Der Start ist etwas allgemeiner: S(0) = 0 und F(0) = 0 sind erlaubt.
- Nur das gewöhnliche SIRS. Gammaverteilungen und Bedingung (C) sind nicht enthalten, Netze auch nicht.

## Nicht enthalten

R0 ≤ 1, Geschwindigkeit des Einpendelns, Stabilität als eigene Aussage, allmählicher Verlust des Schutzes, andere Verteilungen der Schutzdauer, Tod durch die Krankheit, mehrere Bevölkerungen.
