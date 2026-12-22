# Prüfung: Änderungen am Handbeweis des Hauptsatzes (Pull Request 93)

Geprüft: `verallgemeinerung/hauptsatz/SATZ.md` am Commit `27a0d91208580b4327ec4000b83adae63cca270b`, alle Änderungen gegenüber dem Vorgänger `7e26d98`. Danach der Unterschied bis `ff419f6b9386ade22e19977782b00e7913590242` (Nachprüfung unten).
Datum: 22.12.2026. Prüfer: Claude Opus 5.6, frische Sitzung, am Beweis nicht beteiligt.
Gelesen: `CLAUDE.md`, Protokoll Abschnitt 4 (später auch 5 bis 7), `SATZ.md` ganz. Erst nach dem eigenen Urteil: `pruefungen/hauptsatz-handbeweis.md` (Anfang), `pr-071.md`, `gegenlesen-hauptsatz.md` (Kopf und Urteil).

## Urteil

**Bestanden.** Kein Fehler, kein Zirkel, kein Gegenbeispiel. Die neuen Teile tragen und passen zum unveränderten Rest. Vier kleine Befunde, alle nur im Text. Keiner berührt den Satz unter den Voraussetzungen 1 bis 4.

| Geänderte Stelle | Urteil |
|---|---|
| Abschnitt 2: Voraussetzungen 1 und 4, g(y) ≤ y und g(y) > 0 | bestanden |
| Abschnitt 2: „zulässig“, „mit Infektion“, „stabil“, neuer Wortlaut des Satzes | bestanden |
| Abschnitt 2: (K) als „hinreichende“ Bedingung | bestanden, eine Begründung fehlt (Befund 1) |
| Vorbereitung (a) Lösungen, (b) Positivität, (c) Vektor v, (d) Gewichte c | bestanden |
| Schritt 2: geschlossene Städte, ν < γ und ν ≥ γ | bestanden, auch symbolisch |
| Schritt 2: Fall IIa, IIb, IIc mit ausgeschriebenem w, Gleichheitsfall | bestanden |
| Schritt 3: Einschränkung auf offene Städte | bestanden |
| Schritt 4: Konvergenz, Stabilität, Eindeutigkeit, Instabilität ohne Infektion | bestanden |
| Schritt 5: Existenz mit v aus (c) | bestanden |
| Abschnitt 4: Schranken, kein Gleichgewicht mit Infektion, Starts ohne Infektion | bestanden |
| Kopf und Abschnitt 7: Angaben zum Prüfstand | stimmen, die Liste ist unvollständig (Befund 2) |

## Nachprüfung der Änderungen bis `ff419f6`

Gelesen: der ganze Unterschied an `SATZ.md` zwischen `27a0d91` und `ff419f6b9386ade22e19977782b00e7913590242`. **Bestanden. Alle vier Befunde sind erledigt, neue gibt es nicht.**

1. **Starts ohne Infektion: neuer Beweistext, richtig.** Er ist einfacher als mein Vorschlag und ersetzt den Weg über die fünf Glieder. Bei y = 0 ist F = 0, und jede Stadt folgt x̃' = −a x̃ + δ z̃, z̃' = ν x̃ − e z̃. Die Konstanten fallen weg, weil (x0, 0, z0) ein Gleichgewicht ist.
   Die Spur ist −(a + e) < 0, die Determinante ae − δν = μS e + νμR > 0. Eine reelle 2×2-Matrix mit diesen Vorzeichen hat nur Eigenwerte mit negativem Realteil, also läuft jede Lösung nach (x0, z0).
   In geschlossenen Städten ist z̃ = −x̃ und a = ν, also x̃' = −(δ + ν)x̃. Weder Voraussetzung 2 noch (K) kommt vor, der neue Hinweis bei (K) in Abschnitt 2 stimmt also. Der Satzteil ist damit vollständig bewiesen, auch unter (K) allein.
   Der Rest von Abschnitt 4 benutzt diesen Absatz nicht, es entsteht kein Zirkel.
2. **Liste im Kopf:** vollständig. Was nach `27a0d91` am Beweis geändert wurde, steht dort getrennt und richtig.
3. **Vorbereitung (a):** Die Summe heißt N, die Schranke N' ≤ μS − m·N mit m = min(μS, μI, μR) stimmt.
4. **Fall I:** Der Grund für ρ > 0 stimmt. f ist eine nach oben offene Parabel mit f(0) = −δ < 0, also folgt aus f(r/γ) > 0 wirklich τ < r/γ.

Auch der gekürzte Punkt 3 in Abschnitt 7 stimmt. Die Rechnung habe ich nicht wiederholt, weil sich keine Formel geändert hat, die sie prüft.
Die Befunde und Abschnitte unten beziehen sich auf den Stand `27a0d91`.

## Befunde

Schwer: keine. Mittel: keine. Klein:

1. **Abschnitt 2, (K), zusammen mit Abschnitt 4, letzter Absatz.** Der Satz sagt für R0 > 1 jetzt auch, dass Starts ohne Infektion nach (x0, 0, z0) laufen. Laut Text reicht für den Teil R0 > 1 in offenen Städten (K) statt Voraussetzung 2.
   Der Beweis dieses neuen Satzteils in Abschnitt 4 benutzt aber s > 0, λ > 0 und die Schranke (x + y + z)' ≤ μS(1 − (x + y + z)), und alle drei sind dort nur aus Voraussetzung 2 begründet. **Die Aussage stimmt trotzdem.** Es fehlt:
   - λ ist der kleinere Eigenwert der Matrix [[a, −δ], [−ν, e]]. Er ist > 0, weil ae > δν ist.
   - s > 0 gibt es für ν > 0 immer. Für ν = 0 ist s = δ/(e − a), und (K) gibt c(e − a) ≥ δ mit c > 0, also e > a.
   - Beschränkt ist die Lösung nach Vorbereitung (a), ohne Voraussetzung 2.
   - Das Vorzeichen von r − sγ − λ wird bei y = 0 nicht gebraucht.

   Ein Satz dazu genügt. Unter Voraussetzung 2 ist nichts offen.
2. **Kopf, Liste „Danach geändert“.** Es fehlen: Voraussetzungen 1 und 4 samt dem Satz über g(y) ≤ y, die Fälle IIa, IIb und IIc, der Schluss „also auch y = y*“ und die Einschränkung in Schritt 3. Diese Stellen sind hier mitgeprüft.
3. **Vorbereitung (a), Bezeichnung.** S heißt dort die Summe x + y + z, zugleich steht μS für die Sterberate. „S' ≤ μS − μ S“ unterscheidet sich nur durch ein Leerzeichen. Lies: S' ≤ μS − μ·S mit μ = min(μS, μI, μR). Ein anderer Buchstabe für die Summe wäre klarer.
4. **Fall I, unverändert:** „ρ = e − δ/t > 0“ steht ohne Grund da. Er lautet: f(r/γ) = (er − δγ)/γ > 0, also τ < r/γ und ρ = r − τγ > 0.

## Nachgerechnet

**(a), (b).** Aus g(y)/y fallend folgt für 0 < b < a: g(a) − g(b) ≤ (a − b)·g(b)/b ≤ a − b, also Lipschitz. g > 0 folgt aus dem Grenzwert 1 nahe 0 und der Monotonie. Die drei Randbedingungen stimmen, S' stimmt.
Der Schluss „Größe ≥ 0 und gleich 0 bei t₁ > 0, also Ableitung 0“ ist richtig, weil die Lösung stetig differenzierbar ist und t₁ innen liegt. In der Reihenfolge x, y, z wird nichts vorweggenommen. Bei einer einzelnen Stadt ist der Weg durch das Netz leer, das schadet nicht.

**(c), (d).** Die Ähnlichkeit stimmt: diag(r)⁻¹ · (x0_i W_ij/r_j) · diag(r) = x0_i W_ij/r_i. Für die Gewichte ist die Zeilensumme von β gleich m_i und die Spaltensumme gleich m_j. Irreduzibel bleibt L, weil x* > 0 und g_ij(y_j*) > 0 sind.

**Geschlossene Städte.** α = ρ = f = 0 und γ = (γ − ν)x* + (δ + γ)z* stimmen. Beide Formeln für E/D sind exakte Identitäten. ξ'p = (1 − ν/γ)x < 1 gilt, weil x < 1 ist. k = γ/((δ + γ)z*) = 1 − s > 0 gilt.
A ≥ s heißt νγ + δγ ≥ 0. E = 0 gibt b = 1 und u = 1, dann y = 1 − x − z = y*.

**Fall II.** er − δγ = δμI + γμR + μIμR stimmt. In IIb folgt R = (1 − ν/γ)ρx*/(f z*) aus dem angegebenen w, und R > 1 ist genau H(c) < 0. In IIc folgt aus dem angegebenen w genau R = 1 + 2P*/(tz*).
Auch die unveränderten Teile (Formel (1) und (2), Fall I, A ≥ s + ℓ, C ≥ 0, die Abschätzung in IIc) habe ich nachgerechnet, weil die neuen darauf aufbauen.

**Schritt 4.** V ist auf zulässigen Zuständen mit lauter positiven Werten definiert, alle Gewichte sind > 0. V ≤ m hält jede Größe in einem festen Intervall weg von 0. Darum liegt Ω im Bereich, wo V' < 0 außer in E* gilt.
Der Start bei t₀ > 0 statt 0 ist nötig und richtig, weil V bei Starts am Rand nicht definiert ist. Der gestörte Zustand bei der Instabilität hat in geschlossenen Städten weiter Summe 1.

**Schritt 5.** T und x0 folgen aus den Gleichungen, in beiden Fällen. Φ bildet das Intervall in sich ab, und es ist nicht leer, weil εv ≤ Φ(εv) < x0/T ist. In geschlossenen Städten hat der Fixpunkt Summe 1.

**Kein Zirkel.** Schritt 5 benutzt nur (c). (d) und die Schritte 1 bis 4 benutzen das Gleichgewicht aus Schritt 5. Die Eindeutigkeit in Schritt 4 benutzt nur (b) und die Konvergenz.

**Abschnitt 4.** Die drei neuen Schranken folgen direkt aus den fünf Gliedern und y ≥ 0. Bei y = 0 bleiben vier Glieder, und R0 ≤ 1 wird nur für die Glieder y_i/v_i und xF ≤ r v_i M gebraucht, die dann entfallen.

## Eigene Rechnung

`code/pr-093-handbeweis/check.py`, neu geschrieben, ohne `check_v.py`. Ausgaben in `results.txt`. Der Teil `symbolic` ist exakt, alles andere Gleitkomma, also ein Hinweis und kein Beleg.

| Teil | Ergebnis |
|---|---|
| Formel (1), (2), beide Formeln für geschlossene Städte, Fall I, C und seine Schranke | exakte Identitäten |
| E ≥ 0 direkt aus der Definition, 4,8 Millionen Zustände, alle Fälle samt IIc, auch unter (K) allein | nie verletzt |
| Kontrolle: Gewichte w und κ mal 0,3 | in jedem Fall verletzt, die Suche findet also Fehler |
| V' auf 400 gemischten Netzen, offene und geschlossene Städte, eigene Kurve je Städtepaar | nie > 0 |
| Je 60 Verläufe: ohne Infektion bei R0 = 3 unter (K), mit Infektion bei R0 = 3, mit Infektion bei R0 = 0,8 | alle am vorhergesagten Ziel |

Die Verläufe ohne Infektion habe ich mit fest auf 0 gehaltenem y gerechnet. Ohne das endeten im ersten Versuch 28 von 60 woanders. Nachgesehen: In allen 28 war y durch Rundung im Löser von 0 weggelaufen (größter Wert je Lauf mindestens 0,05). Das
widerspricht dem Satz nicht: y = 0 bleibt exakt erhalten, ist bei R0 > 1 aber instabil.

## Nicht geprüft

- Lean, die Übereinstimmung von `SATZ.md` mit `lean/SIRS/Unified/` und die GitHub-Prüfungen.
- Neuheit und Literatur.
- Die übrigen Dateien in Pull Request 93, auch die Tabelle im Kopf von `gegenlesen-hauptsatz.md`.
- Unverändert und hier nicht neu geprüft: die Tabelle der Sonderfälle in Abschnitt 2, Abschnitt 5 und die Zahlen in Abschnitt 6.
- Bekannte Sätze (Existenz und Eindeutigkeit, Invarianz am Rand, Perron und Frobenius, Knaster und Tarski) sind benutzt, nicht bewiesen.

Prüfer und Verfasser sind dasselbe Modell, gemeinsame blinde Flecken sind möglich. Kein Mathematiker hat das gelesen. Diese Prüfung ändert den Status nicht, dafür gilt Abschnitt 4 des Protokolls.
