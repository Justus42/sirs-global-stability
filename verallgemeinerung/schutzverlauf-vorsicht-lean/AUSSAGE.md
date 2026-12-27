# Aussage: Die Infektion pendelt sich auch ein, wenn Menschen bei hohen Fallzahlen vorsichtiger werden

Stand 27.12.2026, Claude Opus 5.6 (KI). Datei: `lean/SIRS/InfectionResponse/Statement.lean`. Die Aussage hat eine andere Sitzung vor dem Beweis gelesen, an der Lean-Datei wurde danach nichts geändert (Bericht: `../../pruefungen/schutzverlauf-vorsicht-lean-aussage/`). Der Beweis steht in Lean in `lean/SIRS/InfectionResponse/`, der Weg in `BEWEIS.md`. Eine dritte Sitzung hat ihn geprüft und nichts zu ändern gefunden (`../../pruefungen/schutzverlauf-vorsicht-lean/BERICHT.md`). Status **geprüft**: Der volle GitHub-Lauf zu PR 410, der diesen Beweis enthält, ist grün, gemergt als `0082185`. Handbeweis mit einem allgemeineren Schutzverlauf: `../schutzverlauf-verstaerkung/SATZ.md`, Satz 7 mit Lemma 6. Einordnung in die Literatur: `../../literatur/2026-12-27_schutzverlauf-sirs-neuheit.md` und `../../literatur/2026-12-27_schwankung-saettigung-neuheit.md`. Neuheit wird nicht behauptet.

## Modell

Das Netzmodell aus `lean/SIRS/InfectionNetwork/Statement.lean` (endlich viele Städte, eigene Raten, eigener Ansteckungsverlauf für jedes Paar, Geburten und Todesfälle erlaubt) mit einer einzigen Änderung: Ein Empfänglicher in Stadt `i` steckt sich nicht mit der Rate `F i` an, sondern mit `g i (F i)`. Jede Stadt darf ihre eigene Funktion `g i` haben.

**Zulässige Reaktion `g` (`IsResponse g r`):**

- `g 0 = 0`.
- Mehr Ansteckende führen nie zu weniger Ansteckungen (`g` fällt nicht).
- Die Wirkung je Ansteckendem wächst nie (`g x / x` steigt nicht).
- Bei wenigen Fällen ist `g x` ungefähr `r · x` mit `r > 0`.

Beispiele (`ExampleResponses`): `x`, Obergrenze `min x b`, `x/(1+bx)`, `(1−e^(−bx))/b`.

**Nicht erfasst:** Reaktionen, bei denen mehr Fälle zu weniger Ansteckungen führen; Vorsicht, die sich nach vergangenen Fällen oder nach Todesfällen richtet; `x^p` mit `p < 1` (die Steigung bei 0 ist unendlich).

**R0** ist der Spektralradius der Matrix `r i · nextGen i j`, also die Zahl bei wenigen Fällen, bevor jemand vorsichtig wird.

## Aussagen

> **`ExactlyOneCourse`.** Zu jedem Start gibt es genau einen Verlauf, und nichts wird negativ.

> **`EndemicLevel`.** Ist das Netz irreduzibel und R0 > 1, gibt es genau ein Gleichgewicht mit Infektion, mit Infektion in jeder Stadt.

> **`Settling` (Hauptsatz).** Unter denselben Voraussetzungen läuft jeder Verlauf mit Infektion am Start in dieses Gleichgewicht, in jeder Stadt.

> **`OnePopulation`.** Dasselbe für eine Bevölkerung mit ausgeschriebenen Gleichungen: `F₁ = R·g(F₁)/(1+T·g(F₁))` hat genau eine Lösung `F₁ > 0`, `F` läuft gegen `F₁` und der empfängliche Anteil gegen `1/(1+T·g(F₁))`. Dabei ist `T` die mittlere Schutzdauer und `R` das R0 ohne Reaktion.

Kontrollen: **`NoResponse`** (mit `g x = x` ist es genau das bisherige Netzmodell) und **`ExampleResponses`**.

## Unterschiede

- **Zum Handbeweis (Satz 7), der auch schon im Netz gilt:** Weiter geht die Lean-Aussage bei Geburten und Todesfällen, bei `g`, die im Gleichgewicht nicht differenzierbar sind (etwa `min x b` am Knick), bei `lam`, die nur messbar sind, und bei Starts ganz ohne Empfängliche. Enger ist sie beim Schutz: nur zwei Exponentialzeiten statt Bedingung (C).
- **Zum bisherigen Netzmodell:** In `IsCourse` steht zusätzlich `F_nonneg`, weil `g` nur für `x ≥ 0` festgelegt ist. Eindeutig ist der Verlauf damit unter allen mit `F ≥ 0`. Im alten Modell folgt `F ≥ 0` aus den Gleichungen, deshalb gilt `NoResponse` als „genau dann, wenn“.
- **Zum Modell in `lean/SIRS/FixedProtection/Statement.lean`:** Es passt hier nicht, denn es hat keine Reaktion `g`, nur eine Bevölkerung und keine Geburten. Die Brücke sind `NoResponse`, `InfectionNetwork.OnePopulation` und dort `OrdinaryCase`.

## Selbst nachgesehen

Stehen in `BEWEIS.md`, Abschnitt „Geprüft“.
