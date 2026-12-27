# Prüfbericht: Lean-Beweis „Einpendeln im Netz, wenn Menschen bei hohen Fallzahlen vorsichtiger werden“

27.12.2026, Claude Opus 5.6 (KI), dritte Sitzung: nicht der Verfasser und nicht der Leser der Aussage (`../schutzverlauf-vorsicht-lean-aussage/`), an Aussage, Handbeweis und Lean-Beweis nicht beteiligt.
**Geprüft:** Ordner `schutzverlauf-vorsicht-lean-beweis/`, noch nicht im Repo, gebaut auf dem Netzstand `dc20ed1` (PR 392). Anfang der sha256: `Statement` `2979254a` (dieselbe Fassung, die gegengelesen wurde), `Response` `0ff4cbe3`, `Existence` `4306064d`, `Spread` `20ab148a`, `Core` `0e49a9a6`, `Convergence` `e987476d`, `Main` `d444c2b8`, `Controls` `cd79a0c6`, `AUSSAGE.md` `5ba683ff`, `BEWEIS.md` `c1b68704`. Die Datei `SHA256SUMS` stimmt. An den Dateien habe ich nichts geändert.

## 1. Urteil

**Bestanden. Alle sechs Sätze sind bewiesen, und es sind genau die Aussagen aus `Statement.lean`. Am Lean-Code und an den Texten ist nichts zu ändern.**

| Punkt | Ergebnis | Abschnitt |
|---|---|---|
| Ganze Bibliothek gebaut | **hält**, ohne Fehler | 2 |
| Nur die drei üblichen Axiome, in allen Modulen | **hält** | 2 |
| `leanchecker`, alle Module | **hält** | 2 |
| Sätze sind wörtlich die Aussagen | **hält** | 3 |
| Keine Abkürzungen | **hält** | 3 |
| Neuer Schluss für F (`BEWEIS.md`, Abschnitt 5) | **richtig**, von Hand und in Lean | 4 |
| Vom ersten Leser übernommene Teile | **richtig** | 5 |
| 13 Gegenproben | **alle wie erwartet** | 6 |

**Offen bis zum Pull Request:**

- Der Bau in GitHub Actions fehlt noch (Protokoll, Abschnitt 4, Punkt 1). Bis dahin und bis PR 392 auf `main` ist, bleibt der Status „behauptet“.
- In `lean/SIRS.lean` gehört die Zeile `public import SIRS.InfectionResponse.Controls`, in `lean/README.md` eine Tabellenzeile. Beide liegen dem Ordner nicht bei. Ich habe mit der Importzeile gebaut.

## 2. Bau, Axiome, Kernprüfung

Lean und Mathlib 4.37.1, neues Arbeitsverzeichnis ohne Baudateien des Repos, Mathlib aus dem Zwischenspeicher.

- `scripts/check.sh build` (ganzes `SIRS`, Kontrollen, alle Einträge): ohne Fehler, 11,5 Minuten. In den acht neuen Dateien keine Warnung.
- `scripts/check.sh verify`: Quellprüfung samt ihren Kontrollen ohne Beanstandung. Axiom-Audit über alle Module: nur `propext`, `Classical.choice`, `Quot.sound`, auch in den acht neuen (163 Deklarationen).
- `leanchecker` hat alle 412 Module einzeln angenommen, darunter die acht neuen. Auch die absichtlich falschen Beweise des Repos wurden alle erkannt, das Skript endet mit „ALL CHECKS PASSED“ (35 Minuten).
- `check.sh compare` lief nicht, weil `bwrap` im Container fehlt. Es vergleicht nur die Palomar-Einträge, und die sind hier nicht berührt.

## 3. Sind es wirklich die Aussagen?

- **Ja.** `exactlyOneCourse`, `endemicLevel`, `settling`, `onePopulation`, `noResponse` und `exampleResponses` haben als Typ genau die gleichnamige Definition aus `Statement.lean`, ohne zusätzliche Voraussetzung (`s1` bis `s6` in `code/Check.lean.txt`).
- **Ohne die Definitionen des Repos ausgeschrieben** (`written_out`): eine Bevölkerung, alle Gleichungen und Bedingungen in einfachen Begriffen. Der Satz folgt aus `onePopulation`. In den Definitionen ist also nichts versteckt.
- **Nicht leer** (`two_cities`): zwei gekoppelte Städte, Geburten und Todesfälle in einer davon, verschiedene Obergrenzen. Alle Voraussetzungen sind erfüllt, es gibt einen Verlauf mit Infektion, und er läuft in ein Gleichgewicht mit Infektion in beiden Städten.
- **Suche nach Abkürzungen:** kein `sorry`, `axiom`, `native_decide`, `opaque`, `unsafe`, `set_option`, Makro, keine eigene Notation oder Instanz, kein Attribut außer der vorgeschriebenen Kopfzeile. `Regular` und `state_tendsto` haben viele Voraussetzungen. Sie werden in `exists_regular` und `Regular.state` alle bewiesen und tauchen in keinem der sechs Sätze auf.

## 4. Der neue Schluss für F (`BEWEIS.md`, Abschnitt 5)

**Richtig. Text und Lean sagen dasselbe.**

**Warum er nötig ist:** Aus dem Zustand folgt nur g(F) → g(F\*). Ist g dort waagrecht, sagt das nichts über F.

**Schritt 1, J_i → q_i** (`Regular.infections`), von Hand nachgerechnet:

- F_i = F₀_i + V_i. V_i ist eine Faltung einer integrierbaren mit einer beschränkten Funktion, also gleichmäßig stetig. F₀_i → 0 steht in den Voraussetzungen an den Start.
- g_i ist Lipschitz-stetig, also ist auch g_i(V_i) gleichmäßig stetig, und g_i(F_i) − g_i(V_i) → 0.
- Mit S_i → ρ_i folgt J_i − ρ_i g_i(V_i) → 0. Damit unterscheidet sich y_i′ von w = ρ_i g_i(V_i) − (c_i+m_i)y_i\* nur um etwas, das gegen 0 geht.
- y_i hat einen Grenzwert und w ist gleichmäßig stetig, also w → 0 (`tendsto_zero_of_deriv`, aus dem SIRS-Beweis). Das ergibt J_i → (c_i+m_i)y_i\* = q_i. Es wird nirgends durch etwas geteilt oder g umgekehrt.

**Schritt 2, F_i → F_i\*** (`conv_tendsto`, `Regular.force`): Der Integrand ist durch |k_ij|·M beschränkt und konvergiert für jedes u gegen k_ij(u)·q_j. Majorisierte Konvergenz gibt Σ_j K_ij q_j, und das ist F_i\* nach der Gleichung des Gleichgewichts. Gebraucht wird J_j → q_j in **allen** Städten, und genau das wird übergeben.

**Probe in Lean** (`plateau`, `plateau_exists`): Obergrenze b und 1 + T·b < R0. Dann liegt F\* echt auf dem waagrechten Stück, und F läuft gegen den genauen Wert R0·b/(1 + T·b). Der Fall kommt vor. Hier hätte der alte Schluss versagt.

## 5. Vom ersten Leser übernommene Teile

Sie stimmen mit seinem Bericht überein, bis auf die Schreibweise der Aufrufe. Bei `onePopulation` stehen jetzt die bewiesenen Sätze an der Stelle der Voraussetzungen. Alles von Hand nachvollzogen:

- **`Response.lean`, sechs Sätze:** `nonneg`, `le_slope`, `pos`, `lipschitz`, `lower`, `entropy`. Bei `entropy` liegt w = g(x)/g(x₁) zwischen 1 und u = x/x₁. Aus ln(u/w) ≤ u/w − 1 und (u−w)(w−1) ≥ 0 folgt w − ln w ≤ u − ln u. Eine Ableitung in x₁ kommt nicht vor.
- **`Main.lean`, `T` bis `endemic_unique`:** T ist die mittlere Schutzdauer samt Sterblichkeit, S = 1/(1+T·g(F)) stimmt. Die Eindeutigkeit vergleicht zwei Gleichgewichte an der Stadt mit dem größten Verhältnis. Sie ist streng, weil g(x)/(1+T·g(x)) auch dann echt langsamer als x wächst, wenn g linear oder waagrecht ist. Verschwindet eine ganze Zeile der Matrix, wäre F dort 0, das ist ausgeschlossen.
- **`Controls.lean`, drei Sätze:** `exampleResponses` (bei der Exponentialfunktion über die Sehne), `noResponse` (F ≥ 0 folgt im alten Modell aus dessen Eindeutigkeitssatz) und `onePopulation` (jede positive Lösung der Gleichung ist ein Gleichgewicht, also gibt es nur eine).

**Die übrigen neuen Teile, ebenfalls gelesen:**

- **Existenz und Eindeutigkeit des Verlaufs:** Abwandlung des Netzbeweises. Neu sind zwei getrennte Schranken, M₀ für F und M für g(F), und der Faktor r_i. Am Ende wird gezeigt, dass die Abschneidung nie greift.
- **Zustand:** In `state_tendsto` sind g(F) und Vergangenheit P = σF getrennt, verbunden nur durch die Ungleichung (1) aus `BEWEIS.md`. Sie wird in der Richtung benutzt, in der sie bewiesen ist. Die Gewichte passen zu den Kernen σ_i k_ij.
- **Gleichgewicht:** Die Unterlösung aus dem Netz ohne Reaktion ist richtig, weil dort S′ < 1 echt gilt. Knaster-Tarski auf dem Quader [a, b] gibt den Fixpunkt, und a > 0 macht ihn positiv.

## 6. Gegenproben

`code/controls.sh` ändert jeweils nur `Statement.lean` und baut neu. Ausgabe in `code/controls.txt`.

- **Kontrolle:** Nur ein Kommentar geändert, wird angenommen.
- **Zwölf inhaltliche Änderungen, alle abgelehnt:** 1 ≤ R0, ohne Irreduzibilität, ohne Infektion am Start, R0 ohne die Steigungen r_i, zwei falsche Grenzwerte in `OnePopulation`, F statt g(F) in der Gleichung für F, F ohne Vorzeichen, g darf fallen, g(x)/x darf wachsen, Steigung 0, Steigung ohne Bezug zu g.

Eine Ablehnung zeigt, dass der Beweis die Bedingung benutzt, nicht dass die geänderte Aussage falsch ist. Für „ohne Infektion am Start“ ist auch das bewiesen (`infection_needed`).

## 7. Grenzen

- Der Beweis stützt sich auf den Netzbeweis aus PR 392 und den Beweis für eine Bevölkerung. Beide sind hier mitgebaut und mit Axiom-Audit und Kernprüfung geprüft, aber nicht noch einmal gelesen.
- Die Literaturangaben in `AUSSAGE.md` und Satz 7 habe ich nicht nachgeprüft. Eine Neuheit behaupten die Texte nicht.
- Prüfer, Leser und Verfasser sind dasselbe KI-Modell. Kein Mathematiker hat das gelesen.

## 8. Nachrechnen

`InfectionResponse/` auf `dc20ed1` nach `lean/SIRS/`, Importzeile in `lean/SIRS.lean`. In `lean/`: `scripts/check.sh build`, dann `scripts/check.sh verify`. `code/Check.lean.txt` als `.lean` mit `lake env lean`. Gegenproben: `controls.sh LEAN_ORDNER ARBEITSORDNER`, rund 3 Minuten.
