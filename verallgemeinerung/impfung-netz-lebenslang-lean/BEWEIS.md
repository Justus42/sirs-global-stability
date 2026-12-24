# Städtenetze mit Impfung und zwei Stadien: lebenslange Immunität, wie sie in Lean steht

Stand 24.12.2026, Claude Opus 5.6 (KI). Lean nimmt die Beweise an. Eine zweite Sitzung desselben KI-Modells hat den Stand `1a5b763` mit Aussage und Klartext verglichen und nur kleine Textbefunde gefunden (`pruefungen/netzsatz-lebenslang-lean.md`). Den gültigen Status führt `STATUS.md`. Kein Mathematiker hat das gelesen. Neuheit: nicht gesucht, siehe Abschnitt 2.
Baut auf `impfung-netz-einfach-lean/BEWEIS.md` und `impfung-netz-schwelle-lean/BEWEIS.md` auf. Modell und Bezeichnungen von dort.

## 1. Was bewiesen ist

Aussagen: `lean/SIRS/VaccinatedNetwork/PermanentStatement.lean`. Beweise: `PermanentMain.lean`, `PermanentCert.lean` und `Extinction.lean` im selben Ordner.

Voraussetzungen (`Params.Basic`): endlich viele Städte, alle Raten je Stadt verschieden, α > 0, γ + μ > 0, **δ + μ > 0**, alle übrigen Raten ≥ 0, Netz unzerlegbar. Neugeborene werden nicht geimpft. Neu ist nur δ + μ > 0 statt δ > 0: In einer Stadt darf die Immunität lebenslang halten (δ = 0), wenn es dort Geburten gibt (μ > 0). Ohne Geburten und ohne Immunitätsverlust kämen nie neue Empfängliche nach, dieser Fall bleibt ausgeschlossen.

> **`lifelongThresholdTheorem`.** In jeder Stadt gelte **κ ≤ γ oder δ + ν ≤ γ oder δ = 0**. Dann:
> - Ist R0 ≤ 1, dann stirbt die Infektion aus: Der Zustand ohne Infektion ist stabil, und jeder Verlauf läuft dorthin.
> - Ist R0 > 1, dann gibt es genau ein Gleichgewicht mit Infizierten. Es ist stabil, und jeder Verlauf läuft hinein, bei dem am Anfang noch jemand andere anstecken kann. Der Zustand ohne Infektion ist nicht stabil.

Verschiedene Städte dürfen verschiedene Fälle erfüllen. Städte mit und ohne lebenslange Immunität dürfen im selben Netz vorkommen.

> **`coveredLifelongTheorem`.** Dasselbe mit der etwas schwächeren Bedingung κ ≤ γ oder `Params.CondA` aus `impfung-netz-einfach-lean/BEWEIS.md`. Für δ = 0 und κ > γ gilt `Params.CondA` von selbst.

> **`lifelongUnconditionalTheorem`.** Für alle Raten ohne weitere Bedingung: Aussterben bei R0 ≤ 1, genau ein Gleichgewicht mit Infizierten bei R0 > 1.

Diese drei Sätze enthalten `simpleThresholdTheorem`, `coveredThresholdTheorem` und `unconditionalTheorem`.

**Was der dritte Fall bringt:** Für δ = 0 und ν ≤ γ gilt δ + ν ≤ γ ohnehin. Eigens gebraucht wird „oder δ = 0“ also nur, wenn man aus dem ersten Stadium schneller genest als aus dem zweiten **und** schneller geimpft wird, als man aus dem zweiten Stadium genest. Der eigentliche Gewinn ist, dass δ = 0 überhaupt erlaubt ist.

**Nicht enthalten:** κ > γ mit so kurzer Immunität, dass `Params.CondA` nicht gilt (dann ist insbesondere δ + ν > γ). Den Satz für alle Raten beschreibt `impfung-netz-alle-raten-lean/BEWEIS.md`.

**Beispiel in Lean** (`PermanentExample.lean`): `ringLifelong`, ein Ring aus drei verschiedenen Städten mit R0 > 1. In einer hält die Immunität lebenslang, in einer ein Jahr, in einer zehn Tage.

## 2. Was schon bekannt war

Für δ = 0 in allen Gruppen und **gleiche** Raten α, κ, γ in allen Gruppen (μ, ν und die Ansteckung dürfen verschieden sein) ist die globale Stabilität bei R0 > 1 bekannt: Ottaviano, Sensi, Sottile, arXiv 2202.02993v2, Theorem 14, mit Impfung und beliebigem Netz. Dieser Fall ist hier **nicht neu** und muss zitiert werden. Zur R0-Formel dort und zu den übrigen bekannten Sätzen derselben Arbeit siehe `impfung-netz-alle-raten-lean/BEWEIS.md`, Abschnitt 2. Darüber hinaus gehen die verschiedenen Raten je Stadt und die Mischung mit Städten, in denen die Immunität nachlässt. Ob das anderswo steht, wurde nicht gesucht.

## 3. R0 ≤ 1 (`exists_barrier_zero` in `Extinction.lean`)

Wie in `impfung-netz-schwelle-lean/BEWEIS.md`, Abschnitt 3, mit D = x − X, A = μ + ν, r = α + κ + μ, und wieder fällt die größte von vier Zahlen je Stadt. Nur die dritte Zahl ist anders, denn η = δ/A wäre jetzt 0. Für δ = 0 ist

```
(D + a)' = −A(D + a) + (A − r)a .
```

Mit p = A/(A + r) < 1 ist A − r < Ap, denn (A − r)(A + r) < A². Die dritte Zahl ist (D + a)/(pv). Sei m > 0 die größte Zahl, also a ≤ vm. Wähle c > 0 mit p + 2c < 1.

- **Dritte am größten:** D + a = pvm, also (D + a)' = −Apvm + (A − r)a < 0. Für r ≤ A folgt das aus a ≤ vm, für r > A ist es klar.
- **Erste am größten:** vm = a(1 + ca), also D ≤ p·a(1 + ca) − a ≤ −(1 − p − c)a < −ca. Der Rest geht wie dort.
- **Zweite und vierte:** wie dort.

Es darf Städte mit δ = 0 und mit δ > 0 zugleich geben, weil jede Stadt ihre eigenen Zahlen hat.

## 4. R0 > 1 (`PermanentCert.lean`)

Nach `impfung-netz-einfach-lean/BEWEIS.md`, Abschnitt 2, genügt eine Funktion je Stadt. Mit u = x − x\*, b = a − a\*, m = ν + μ, T = (a/a\*)/(y/y\*), B = x\*f\* ist sie zusätzlich zur üblichen Funktion

```
c a* G(T) + η (u + b)² .
```

- Für δ = 0 enthält die Schranke kein z. Übrig ist −cB h(1/s) − c m u²/x. Das reicht für x, aber nicht für a und y.
- **G** ist dieselbe Art Funktion wie für Städte mit κ ≤ γ, hier mit der festen Abschneidezahl 1/2. Ihre Ableitung liefert zusammen mit dem frei wählbaren w einen Term, der für T ≠ 1 streng negativ ist (`reserve_pos`). Eine Bedingung an κ und γ kommt nicht vor.
- **Das Quadrat:** (u + b)' = −(mu + rb), also r·((u + b)²)' ≤ (m + r)²u² − r²b². Für kleines η deckt die Hälfte von c m u²/x den ersten Teil, denn x ≤ ρx\*. Übrig bleibt −ηrb².

Gleichheit gibt es nur für u = 0, b = 0, T = 1, also im Gleichgewicht der Stadt.

## 5. Umbau der älteren Dateien

Damit beide Fälle dieselben Beweise benutzen, wurde `Params.Valid` in `Params.Basic` (ohne δ > 0) und die Zusatzforderung δ > 0 geteilt. `Params.Valid` bedeutet dasselbe wie vorher, und kein älterer Satz sagt etwas anderes als vorher. Im Gebiet `Params.domain` steht statt z + μ/δ > 0 jetzt δz + μ > 0, für δ > 0 ist das gleichwertig. Bei δ > 0 kann z im Gebiet weiterhin 0 sein, wenn es Geburten gibt.

## 6. Schwache Stellen

1. Abschnitt 2 stützte sich auf frühere Berichte im Repo (`literatur/2026-12-23_vermutung-15-netz-langsame-impfung.md`, `pruefungen/pr-123.md`). Die Prüfung hat das Original (Abschnitt 5.1, Theorem 14) nachgelesen und die Wiedergabe bestätigt.
2. Das Beispiel `ringLifelong` braucht den dritten Fall „δ = 0“ nicht, siehe Abschnitt 1. Ein Beispiel, das ihn braucht, steht im Prüfbericht.
