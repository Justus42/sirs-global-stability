# Verstärkungen des SIRS-Satzes: Herleitungen

27.12.2026, Claude Opus 5.6 (KI). Status **behauptet**: Handbeweise aus einer Erkundung, kein Lean, von keinem Mathematiker gelesen. Abschnitte 1 bis 3 hat am Stand `40e3ba3` eine andere Sitzung desselben KI-Modells gelesen (`../../pruefungen/pr-383.md`). Ihre Befunde sind danach eingearbeitet. Die Abschnitte 4 bis 6 hat niemand gelesen. Neuheit nicht behauptet. Rechnungen in Gleitkomma sind Hinweise, keine Belege. Rangliste und Einordnung: `BERICHT.md`.
[Q] = `../schutzverlauf-klasse/SATZ.md`, [C] = `../schutzverlauf-sirs/SATZ.md`, [U] = `../schutzverlauf-ungleichung/SATZ.md`.

Modell wie in [Q] 1: ζ ist die Zeit von der Ansteckung bis zur Rückkehr der vollen Empfänglichkeit (die ansteckende Zeit zählt mit), P(t) = P(ζ > t), T = E ζ, S = 1 − P∗J, J = S·F, F = λ̄∗J, R0 = ∫λ̄, zulässig ist λ̄ ≤ c·P. Bedingung **(b)**: Re P̂(iω) = E sin(ωζ)/ω ≥ 0 für alle ω > 0.

## 1. Wie stark muss die Schutzdauer mindestens schwanken?

**Satz 1.** Gilt (b) und ist 0 < T < ∞, dann ist E ζ² ≥ π²T²/8. Der Variationskoeffizient (Standardabweichung geteilt durch Mittelwert) ist also mindestens √(π²/8 − 1) ≈ 0,4834. Die Schranke wird angenommen.

*Beweis.* E ζ² < ∞ darf man annehmen. Sei L > 0 und β = 2L²/π². Für 0 < z < L ist (Fourierreihen von z(L−z) und der Konstanten β)

```
z² − Lz + β = Σ_{k≥1} d_k sin((2k+1)πz/L) ,     d_k = 8L²/(π³(2k+1)) · (1 − 1/(2k+1)²) ≥ 0 .
```

Der Summand k = 0 fällt durch die Wahl von β weg. Die rechte Seite ist ungerade und 2L-periodisch, an Vielfachen von L ist sie 0, sonst liegt sie zwischen −β und β, denn auf (0, L) gilt β − L²/4 ≤ z² − Lz + β ≤ β. Für z ≥ L ist die linke Seite ≥ β, für z = 0 ist sie β. Also gilt „links ≥ rechts“ für alle z ≥ 0. Die Teilsummen sind gleichmäßig beschränkt und konvergieren überall. Mit z = ζ und Erwartungswert (dominierte Konvergenz) ist

```
E ζ² − L·T + 2L²/π² ≥ Σ d_k E sin(ω_k ζ) ≥ 0 ,     ω_k = (2k+1)π/L .
```

L = π²T/4 gibt E ζ² ≥ π²T²/8. *Schärfe:* Dichte π(1−z)sin(πz) auf [0,1], also P(z) = (1−z)cos πz + sin(πz)/π, hat T = 4/π², E ζ² = 2/π². (b) gilt, weil P(z) auf [−1,1] gerade fortgesetzt ein Vielfaches der Faltung von cos(πx) auf [−1/2,1/2] mit sich selbst ist, die Fouriertransformierte ist also ein Quadrat. ∎

**Keine Umkehrung:** Große Schwankung allein genügt nicht. Bei der Gammaverteilung mit Form 3 schwankt ζ um 58 Prozent und (b) ist verletzt.

## 2. Verletzt der Schutzverlauf (b), gibt es echte Dauerwellen

**Satz 2.** Sei T < ∞ und Re P̂(iω) < 0 für ein ω > 0. Dann gibt es für **jedes** R0 mit 1 < R0 < 1 + 2T·|Re P̂(iω)|/|P̂(iω)|² und jede genügend kleine Amplitude a > 0 ein zulässiges λ̄ mit ∫λ̄ = R0 (stetig, beschränkter Träger, **es hängt von a ab**) und eine nichtkonstante, positive Lösung auf ganz ℝ mit Periode 2π/ω, deren Grundschwingung die relative Amplitude a hat. Nimmt man die eigene Vergangenheit einer solchen Lösung als Start, läuft der Verlauf nie ins Gleichgewicht.

*Beweis.* Sei F* = (R0−1)/T, S* = 1/R0, J* = S*F*, λ̄ = R0·ℓ mit einer Wahrscheinlichkeitsdichte ℓ. Mit J = J*(1+u) wird aus dem Modell J = (1 − P∗J)·λ̄∗J die Gleichung

```
(1+u) = (1 − F*·P∗u)(1 + ℓ∗u)     (weil 1 − P∗J = S*(1 − F*·P∗u)) ,                                  (1)
```

und die Linearisierung hat auf der n-ten Schwingung e^{inωt} den Faktor Λ_n = 1 + F*P̂(inω) − ℓ̂(inω).

*(i) Λ_1 = 0 ist erreichbar.* Schreibe −P̂(iω) = A + iB mit A = |Re P̂| > 0 und B = (1 − E cos ωζ)/ω ≥ 0. B = 0 hieße cos ωζ = 1 fast sicher, dann wäre auch E sin ωζ = 0. Also B > 0. Sei θ ∈ (0, π) mit tan(θ/2) = A/B und d = θ/ω < π/ω. Dann zeigt 1 − e^{−iθ} = 2 sin(θ/2)·(sin(θ/2) + i cos(θ/2)) in dieselbe Richtung wie A + iB. Mit ε = F*|P̂(iω)|/(2 sin(θ/2)) = F*|P̂(iω)|²/(2A), also 0 < ε < 1, erfüllt das Maß ℓ₀ = (1−ε)δ_0 + εδ_d die Gleichung ℓ̂₀(iω) = 1 + F*P̂(iω).
*Dichte statt Punktmassen:* Die Ableitungen von (1−ε) + εe^{−iωd} nach ε und d sind −(1 − e^{−iθ}) und −iεωe^{−iθ}. Sie sind über ℝ linear unabhängig, denn Im[(1 − e^{iθ})·ie^{−iθ}] = cos θ − 1 ≠ 0. Ersetzt man beide Punktmassen durch genügend schmale glatte Buckel auf [0, ∞), lässt sich Λ_1 = 0 deshalb durch kleine Änderung von ε und d wieder herstellen.
*Zulässig:* E sin ωζ < 0 erzwingt P(ζ > π/ω) > 0. P wächst nie, ist also auf [0, π/ω] nach unten positiv beschränkt, und dort liegt der Träger.

*(ii) Λ_n ≠ 0 für n ≠ ±1.* Λ_0 = F*T > 0, Λ_{−n} ist zu Λ_n konjugiert. Nach Riemann-Lebesgue geht Λ_n → 1, also könnten nur endlich viele n ≥ 2 stören. Auf einem Intervall, auf dem ℓ positiv ist, gibt es eine glatte kleine Funktion p mit p̂(0) = p̂(iω) = 0 und p̂(inω) ≠ 0 für diese n, weil die Funktionen 1, cos ωt, sin ωt, cos nωt, sin nωt auf einem Intervall linear unabhängig sind. ℓ + τp mit kleinem τ > 0 hat dann Λ_n ≠ 0 für alle n ≠ ±1 und weiterhin Λ_1 = 0.

*(iii) Verzweigung.* Suche u = a(cos ωt + w) mit w ohne die Schwingungen n = ±1, im Raum der stetigen Funktionen auf dem Kreis der Länge 2π/ω. (1) geteilt durch a lautet: Linearteil + a·(glatter Rest) = 0. Unbekannt sind w und die zwei Zahlen (ε, d) in ℓ. Bei a = 0 ist w = 0 mit dem ℓ aus (i), (ii) eine Lösung. Die Ableitung nach w ist auf den übrigen Schwingungen umkehrbar (Identität plus kompakter Operator, kein Kern nach (ii)), die nach (ε, d) auf den Schwingungen ±1 nach (i). Sie hängt stetig differenzierbar von (ε, d) ab, weil das Verschieben eines glatten Buckels in L¹ stetig differenzierbar ist. Der Satz über implizite Funktionen gibt für jedes kleine a eine Lösung mit unverändertem R0, mit Werten (ε, d), also einem λ̄, die von a abhängen. Für kleines a sind J, F > 0 und S nahe 1/R0, also zwischen 0 und 1. Die Schwingung ±1 hat Anteil a/2 ≠ 0, also ist J nicht konstant. ∎

**Folgerung 3 (genaue Grenze für Gammaverteilungen).** ζ sei gammaverteilt mit Form k. Dann sind gleichwertig: **(1)** Für jedes zulässige λ̄ und jedes R0 > 1 läuft jeder Verlauf mit Infektion ins Gleichgewicht. **(2)** k ≤ 2, das heißt ζ schwankt um mindestens 1/√2 ≈ 71 Prozent seines Mittelwerts.
*Beweis.* k ≤ 1: [Q] Satz 1. 1 < k ≤ 2: [C]. k > 2: E sin ωζ = r^k sin(k·arctan(ωT/k)) mit r > 0 wird negativ, sobald k·arctan(ωT/k) in (π, 2π) liegt, dann Satz 2. ∎
**Folgerung 4.** Ansteckung über eine exponentiell verteilte Zeit I, danach unabhängig ein gammaverteilter Schutz D mit Form m: Für m = 1 pendelt sich jeder Verlauf ein ([C]). Für m > 1 gibt es eine Ansteckungskurve mit Wellen (sie lässt sich so wählen, dass nur während I angesteckt wird, die Kraft ist dabei im Allgemeinen nicht konstant), denn der Winkel von E e^{iωζ} läuft gegen (1+m)π/2 > π, erreicht also Werte in (π, 2π). m < 1 siehe Abschnitt 4.
**Folgerung 5.** Schwankt ζ um weniger als 48,3 Prozent, gibt es nach Satz 1 und 2 für beliebige Form der Verteilung einen zulässigen Verlauf der Ansteckungskraft mit Dauerwellen.

**Grenzen der Aussage.** „Es gibt eine Ansteckungskurve“ heißt nicht „bei dieser Krankheit“. Im Beweis ist die Kurve künstlich (viel Ansteckung sofort, der Rest später), und nahe an der Grenze reichen die R0-Werte nur knapp über 1 (Form 3: bis 1,31, Form 4: bis 1,72, `results/r0_range.txt`). Ob es darüber Wellen gibt, sagt Satz 2 nicht. „Jeder Verlauf“ und „es gibt Wellen“ beziehen sich auf Starts, bei denen am Anfang auch Geschützte und Genesene da sind.

## 3. Vorsicht oder Sättigung: J = S·g(F)

**Voraussetzungen.** Jedes g_i ist stetig mit g_i(0) = 0, steigt oder bleibt gleich, g_i(x)/x fällt oder bleibt gleich, und 0 < g_i'(0) < ∞. R0 ist der Spektralradius der Matrix (g_i'(0)∫λ̄_ij), bei einer Bevölkerung also g'(0)·∫λ̄. Es sei **R0 > 1** und das Netz **irreduzibel**. **Start** wie in [Q] 4: S_i(0) > 0 überall, F(0) ≠ 0, F bei 0 rechtsstetig, die Anfangsterme sind beschränkt und klingen ab. g_i ist im Gleichgewichtswert F_i* differenzierbar. F* hängt von λ̄ ab: Soll der Satz für jedes λ̄ gelten, muss g_i auf ganz (0, ∞) differenzierbar sein. Bei g(x) = min(x, c) ist der Fall F* = c ausgenommen. Lemma 6 braucht nur die beiden Monotonien. Nicht erfasst ist g(x) = x^p mit p < 1 (g'(0) = ∞).

**Lemma 6.** Für Q(X) = ln⟨X⟩ − ⟨ln X⟩ gilt Q(g(F)) ≤ Q(F).
*Beweis.* h(x) = ln g(e^x) fällt nie und x − h(x) fällt nie. Sei x = ln F, Y = h(x) − ⟨h(x)⟩, V = (x − ⟨x⟩) − Y. Y und V sind beide nicht fallende Funktionen von x, ⟨V⟩ = 0. Also ⟨e^{Y+V}⟩ ≥ ⟨e^Y⟩ + ⟨e^Y V⟩ ≥ ⟨e^Y⟩ (Tschebyscheff). Links steht e^{Q(F)}, rechts e^{Q(g(F))}. ∎

**Satz 7 (Beweis bis auf die Übertragung der Vorarbeiten).** Erfüllt P Bedingung (C) aus [C] oder die Bedingung von [Q] Satz 1, dann gibt es unter den genannten Voraussetzungen genau ein Gleichgewicht mit Infektion, und jeder solche Verlauf läuft dorthin, bei jedem zulässigen λ̄_ij. (Im Netz erfüllt jedes P_i eine der beiden Bedingungen.)
*Beweis.* Die Ungleichung (∗) ⟨J/S⟩e^{⟨ln S⟩} ≥ ⟨J⟩ hängt nur an S = 1 − P∗J, sagt jetzt also Q(J_i) ≤ Q(g_i(F_i)). Mit Lemma 6 ist Q(J_i) ≤ Q(F_i), und Q(F_i) ≤ max_j Q(J_j) steht in [Q] 5. Gleichheit gibt S konstant wie dort. Konstante Lösungen erfüllen J_i = g_i(x_i)/(1 + T_i g_i(x_i)) mit x = ∫λ̄·J. Die rechte Seite ist monoton und streng subhomogen, also gibt es genau eine positive. Lokal stabil: In der Linearisierung bekommt ℓ̂ den Faktor e_i = F_i*g_i'(F_i*)/g_i(F_i*) ∈ [0,1], und |e_iℓ̂| ≤ 1 genügt dem alten Argument. ∎
***Offen:*** dauerhafte Infektion und Kompaktheit ([Q] 4) mit g, und der letzte Schritt, in dem neben σφ ein Rest o(|φ|) bleibt, weil g in F* nur differenzierbar ist. Der Prüfer hat beides in `../../pruefungen/pr-383.md`, Abschnitt 3, ausgeführt. Das hat noch keine dritte Sitzung gelesen, bis dahin gilt Satz 7 hier als unvollständig. Für konstante Raten steht das Entsprechende in `../saettigung/SATZ.md`. Fällt g ab einer Stelle, trägt der Beweis nicht. Steigt g(x)/x, kann es mehrere Gleichgewichte geben.

## 4. Offen: verschieden lange geschützte Menschen und Krankheitstote

**Vermutung 8.** ζ = I + D, I exponentiell, D ≥ 0 unabhängig davon mit nie steigendem Risiko, den Schutz zu verlieren (D = 0 und D = ∞ erlaubt). Dann gilt (∗), also Einpendeln für jedes zulässige λ̄, jedes R0 > 1 und jedes Netz.

Darin stecken: jede Mischung aus kurz und lang Geschützten, ein lebenslang geschützter Anteil bei Geburten und Todesfällen, und **Krankheitstote** bei konstantem Zustrom und Ansteckung nach Anzahl (S = S° − K∗J, K nicht wachsend; wer stirbt, kehrt nie in S zurück). Mit gammaverteiltem D wäre die Grenze dann genau Form 1 (Folgerung 4).
*Bekannt:* mit der Zusatzbedingung „e^{ct}λ̄ fällt nie“ ([Q] Satz 2), und für konstante Raten mit drei Sterberaten (`../todesfaelle/SATZ.md`). Dazu käme der beliebige Verlauf der Ansteckungskraft. Bedingung (b) gilt hier immer, das Gleichgewicht ist also stets lokal stabil ([Q] Satz 4).
*Teilergebnis (Skizze):* Der Beweis in [C] trägt, wenn 1/P̂ = cz + B(z) + Σ a_k/(1+B_k(z)) mit c ∈ ℝ, a_k ≥ 0 und Bernstein-Funktionen B, B_k, die bei 0 verschwinden. Das umfasst [Q] Satz 1 und [C] zugleich, aber nicht die Mischungen.
*Schwierigste Stelle:* Eine Speicherfunktion oder schärfere Fassung von [C] Lemma 1. Ein Zertifikat, das nur vom Anteil der Genesenen abhängt, gibt es für Mischungen nach der Rechnung nicht (`results/lp1.txt`: für ein exponentielles D gefunden, für alle sechs Mischungen nicht). Ansätze mit zwei Veränderlichen blieben ohne klares Ergebnis.

## 5. Allmählich nachlassender Schutz

Kein neuer Satz. Für S' entsteht eine Kette von Momenten ohne Abschluss (S' = ∫γ'n − F∫γ²n, dann ∫γ³n und so weiter), und die Ungleichung (5) in [Q] überträgt sich bei großem F nicht. Vermutung B in [Q] bleibt nur gerechnet.

## 6. Rechnungen

`sh run_all.sh`, gut eine Minute.

| Datei | Was | Ergebnis |
|---|---|---|
| `cvlp.py` | kleinstes E ζ²/T² unter (b), lineares Programm auf Gitter | 1,2303 bis 1,2328, Satz 1 sagt 1,2337 (das Gitter prüft (b) nur an endlich vielen ω, liegt also etwas darunter) |
| `checks.py` | Ungleichung und Schärfe in Satz 1, Lemma 6 mit 100 000 Zufallsproben | keine Verletzung über den Abbruchfehler der Reihe (4·10⁻⁴) hinaus. Kontrolle g = x^1,5 schlägt wie erwartet an |
| `wave.py` | ausgerechnete Wellen für Form 2,2 / 2,5 / 3 / 4 | gefunden, Restfehler unter 10⁻¹⁵. Form 4, R0 = 1,70: Neuansteckungen schwanken zwischen 81 und 121 Prozent des Mittels. Form 2 und 1,5: keine, wie erwartet |
| `star6.py` | gezielte Suche nach Verletzungen von (∗), 24 Starts je Fall, F ≤ 100/T | Kontrollen Form 2,5 / 3 / 4: Verletzung gefunden. Kontrolle I = 0,05 mit D Form 1,5: **nicht** gefunden, sie liegt bei kürzeren Perioden, als die Suche abdeckt. Vermutung 8 in 13 Fällen (6 Mischungen, 3 Gammaformen unter 1, 4 mit Krankheitstoten): keine Verletzung. Für kurze Perioden ist das also schwächer |
| `threshold_table.py`, `threshold_check.py` | ab welcher Schwankung wird das Gleichgewicht instabil, wenn die Ansteckungskraft während einer kurzen ansteckenden Zeit konstant ist | siehe `BERICHT.md`. Zwischen Instabilität und Stabilität kann es Fenster geben, die Tabelle nennt die größte Schwankung mit Instabilität. Nur lokal |

Verworfen: Suche mit rückwärtigem Euler-Gitter (`star2.py`, hier nur noch als Fallsammlung, fand die Kontrolle Form 3 nicht) und die erste Suche `star.py` auf grobem Gitter (Scheinverletzungen, die auf dem feinen Gitter verschwinden).
