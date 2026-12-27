# Aussage: Schwankt die Schutzdauer wenig, gibt es Dauerwellen

Stand 27.12.2026, Claude Opus 5.6 (KI). Datei: `lean/SIRS/ProtectionSpread/Statement.lean`. Alle sieben Aussagen sind in Lean bewiesen (`Main.lean`), ohne Lücken und nur mit den drei üblichen Axiomen. Eine andere Sitzung hat den Beweis geprüft, bestanden (`../../pruefungen/pr-395.md`). Status **geprüft**: Der volle GitHub-Lauf zu PR 410, der diesen Beweis enthält, ist grün, gemergt als `0082185`. Die Aussage selbst hat eine andere Sitzung vor dem Beweis gelesen und bestätigt (`../../pruefungen/schutzschwankung-gamma-lean-aussagen/BERICHT.md`, PR 391). Seitdem ist die Datei unverändert. Beweis: `BEWEIS.md`. Handbeweise: `../schutzverlauf-verstaerkung/SATZ.md`, Abschnitte 1 und 2. Neuheit wird nicht behauptet.

## In einfachen Worten

Nach einer Infektion ist man eine Zeit lang geschützt, bei manchen kürzer, bei anderen länger. Entscheidend ist, wie stark diese Dauer von Mensch zu Mensch schwankt, gemessen als Standardabweichung geteilt durch Mittelwert („Schwankung“).

- **Schwankt sie um höchstens 48,34 Prozent**, egal in welcher Form, dann gibt es für jedes R0 knapp über 1 einen denkbaren Ansteckungsverlauf, bei dem die Infektion für immer in Wellen wiederkehrt.
- **Bei der Gammaverteilung** mit Form k gilt das für jedes k > 2, also bei jeder Schwankung unter 1/√2, rund 71 Prozent.

„Denkbarer Ansteckungsverlauf“ heißt: wie ansteckend man zu welcher Zeit nach der Infektion im Mittel ist. Er wird passend zur Schutzdauer gebaut. **Über eine bestimmte Krankheit sagt der Satz nichts.**

**Es geht nur um R0 knapp über 1.** Wie weit „knapp“ reicht, hängt von der Verteilung der Schutzdauer ab (Formel `waveBound`). Für größere R0 sagt der Satz nichts, weder dass es Wellen gibt noch dass es keine gibt. Beispiele mit Zahlen stehen im Prüfbericht, Abschnitt 3.

## Modell

Dasselbe wie in `lean/SIRS/FixedProtection/Statement.lean` (`IsCourse` mit Schutzverlauf `Q`, Ansteckungsverlauf `lam`, Vergangenheit `J₀`), das über `OrdinaryCase` mit dem SIRS-Satz verbunden ist. Neu ist nur, woher `Q` kommt: Die Schutzdauer hat eine beliebige Verteilung `μ` auf [0, ∞) mit endlichem, positivem Mittel, und `Q a` ist die Wahrscheinlichkeit, dass sie länger als `a` ist. Sie zählt ab der Ansteckung, die ansteckende Zeit zählt also mit. Bis zu ihrem Ende ist der Schutz vollständig.

Der Ansteckungsverlauf ist zulässig, wenn er messbar und beschränkt ist und niemand länger ansteckt, als er selbst geschützt ist (`lam a ≤ C · Q a`). Das ist dieselbe Bedingung wie im SIRS-Satz.

**Sinusbedingung:** Das Mittel von sin(ωζ) ist für kein ω > 0 negativ (ζ ist die Schutzdauer). Das ist Bedingung (b) der Handbeweise, denn Re P̂(iω) = E sin(ωζ)/ω.

## Aussagen

| Name | Inhalt | Handbeweis |
|---|---|---|
| `LeastVariation` | Gilt die Sinusbedingung und ist die Varianz endlich, ist die Schwankung mindestens √(π²/8 − 1), und das ist mehr als 0,4834 | Satz 1 |
| `LeastVariationSharp` | Diese Schranke wird angenommen | Satz 1, Schärfe |
| `WavesExist` | Ist das Mittel von sin(ωζ) für ein ω > 0 negativ, gibt es für jedes R0 zwischen 1 und einer angegebenen Schranke einen zulässigen Ansteckungsverlauf und eine Dauerwelle mit Periode 2π/ω | Satz 2 |
| **`LittleVariationGivesWaves`** | Schwankung höchstens 0,4834: Es gibt ein ω und ein R₁ > 1, sodass es für jedes R0 zwischen 1 und R₁ eine Dauerwelle gibt | Folgerung 5 |
| `GammaWaves` | Dasselbe für jede Gammaverteilung mit Form k > 2, dazu ihr Mittel k/r und ihre Schwankung 1/√k | Folgerung 3, eine Richtung |
| `MeanDuration`, `FixedTimeCase` | Kontrollen: Das Mittel ist das Integral von `Q`, und eine immer gleiche Dauer gibt genau das `fixedTime` von `FixedProtection` | |

**Dauerwelle** (`IsWave`) heißt: Vergangenheit zulässig, S und F erfüllen die Gleichungen, bleiben positiv, S unter 1, beide wiederholen sich mit der genannten Periode, und **keine von beiden hat einen Grenzwert**. Die Vergangenheit gehört zur selben Welle: Sie ist periodisch, und ihre letzte Periode vor dem Start stimmt mit der ersten danach überein (`past_periodic`, `past_fits`).

## Unterschiede zum Handbeweis

- Der Ansteckungsverlauf ist nur messbar und beschränkt, nicht stetig. So steht es auch im SIRS-Satz. Im Beweis ist er eine Treppenfunktion.
- Dass es Wellen **jeder** kleinen Größe gibt, steht nicht in der Aussage. Behauptet wird eine Welle.
- `WavesExist` sagt „mit dieser Periode“, nicht „das ist die kleinste“.

## Nicht enthalten

- **Größe der Wellen.** Der Beweis liefert kleine Wellen. Große stehen in `WavesExist` von `FixedProtection`, dort nur für feste Schutzdauer.
- Stabilität, andere Starts, R0 über der Schranke.
- **Die Umkehrung.** Mehr als 48 Prozent Schwankung heißt nicht, dass sich alles einpendelt. Bei der Gammaverteilung mit Form 3 (58 Prozent) gibt es Wellen.
- Die andere Richtung bei der Gammaverteilung (k ≤ 2 pendelt sich ein), dazu Geburten, Todesfälle und Netze.
