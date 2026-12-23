# Prüfung von Pull Request 140: Gegenbeispiel in Lean, unter der Voraussetzung eines Zertifikats

23.12.2026, Prüfer: Claude Opus 5.6 (KI), andere Sitzung als der Verfasser, an Aussage und Beweis nicht beteiligt.
**Geprüfter Stand:** Commit `8783f3c2abf31501aff5f13e4be97e15879fe73f`, Ordner `lean/SIRS/Unordered/Counterexample/`. Am späteren Kopf `ae859a3` ist dieser Ordner unverändert.
sha256: `Statement.lean` `2caeb1deaae4d25320130803232dfda1e479acd17e897cdb4f6f00e777f864b3`, `Certificate.lean` `edf87e6850e3face1ca5ea4d439266cff5b9ababf5310d627d5205a74b43625c`, `Network.lean` `86538be0006a9709dc23dcfdc9ea9b18b2400bed58a38b0ed515a4c518d5413f`, `Main.lean` `9d8056112ad6c23221d526f4312c8dd851da00af177d22cf0115cca3f7a170ac`.

## 1. Urteil

**Bestanden mit Befunden.** Alle Befunde sind klein und betreffen Text. Widerlegen konnte ich nichts.

| Frage | Antwort |
|---|---|
| Sagt `CounterexampleStatement` den Klartext? | Ja. Gleichwertig zu meiner eigenen, ausgeschriebenen Fassung, in Lean bewiesen |
| Verträglich mit `threshold_any_deaths`? | Ja. Die Städte M verletzen (Z) und (B) |
| Ist `Certificate` für die gemeinte Welle erfüllbar? | Numerisch ja, jedes Feld. Kein Feld schließt sie aus |
| Ergeben die Raten das beschriebene Netz? | Ja, Gleichgewicht und R0 exakt nachgerechnet |
| Bau, Axiome, Kernprüfung, Kontrollen, lokal | bestanden |

**Was damit nicht gezeigt ist:** Das Gegenbeispiel selbst ist noch nicht bewiesen. Bewiesen ist „wenn es ein Zertifikat gibt, dann gibt es das Gegenbeispiel“. Meine Rechnung zum Zertifikat ist Gleitkomma, also Hinweis und kein Beleg.

**Protokoll, Abschnitt 4:** Punkt 2 und 4 sind erfüllt. Punkt 3 nur für den Vergleich der Aussage: Ein Beispiel, das die Voraussetzung `Certificate` erfüllt, fehlt in Lean noch. Punkt 1 ist offen, der Lauf „Build“ auf GitHub war an diesem Commit bei Abgabe noch nicht fertig.

Prüfer und Verfasser sind dasselbe Modell, und kein Mathematiker hat das gelesen.

## 2. Befunde, nach Schwere geordnet

**Schwer: keine. Mittel: keine.**

1. **Klein: Der Kommentar klingt nach einem fertigen Ergebnis.** `Statement.lean`, Kommentar über `CounterexampleStatement`: „There is a network …“ und „This refutes that *every* solution with infection converges“. Definiert wird dort nur eine Aussage, und bewiesen ist sie bisher nur unter `Certificate`. Bis das Zertifikat in Lean steht, sollte das dabeistehen. Der Kopf von `Main.lean` sagt es richtig.
2. **Klein: „although that equilibrium is stable“ steht nicht in der Aussage.** Es ist richtig, folgt aber aus `ThresholdTheorem`, nicht aus `CounterexampleStatement`. Das habe ich in Lean gezeigt (`vertraeglich`). Ein Verweis genügt.
3. **Klein: Die Größe der Raten wird nirgends eingeordnet.** Lean setzt K = 10³². In den Städten M sterben Gesunde rund 5·10⁶⁴-mal so schnell wie Infizierte und Immune, und R0 ist etwa 5·10¹⁴. Im Gleichgewicht hat M rund 5·10³²-mal so viele Einwohner wie ohne Infektion. Mathematisch ist das zulässig. Als Krankheit gibt es das nicht, und in jedem Text für Leser sollte das stehen.
4. **Klein: `BEWEIS.md`, letzte Zeile,** nennt für Lean κ = 10⁻²⁰. Lean benutzt κ = 10⁻¹⁶ (`Main.lean`: `K = (10 ^ 16) ^ 2`). Am Kopf `ae859a3` ist die Zeile schon berichtigt.

**Hinweise für die Arbeit am Zertifikat, keine Fehler:**

- **Die Bedingung `ℓ` ist heikel.** Von den 400 Einheitsvektoren hält beim Startpunkt aus `wave_start.npy` nur `inl 199` die Schranke `A_le` ein (2.749 von 3.600). Der schlechteste gibt 1,3·10⁶.
- **Die Welle ist instabil.** Je Schritt wächst eine Störung um bis zu 0,75 %. Für den Beweis schadet das nicht. Eine Simulation über lange Zeit bleibt aber nicht von selbst auf der Welle, und die Aussage sagt nichts darüber, wie viele Starts sich so verhalten. Letzteres steht richtig im Kommentar.

## 3. Die Aussage

Meine Fassung steht in `code/pr-140/eigene_fassung.lean.txt`. Sie baut gegen den geprüften Stand, nur mit den drei üblichen Axiomen.

- **`gleichwertig`:** `CounterexampleStatement` gilt genau dann, wenn es endlich viele Städte, eine irreduzible Matrix W ≥ 0 und positive γ, δ, μS, μI, μR gibt, dazu eine Lösung der drei ausgeschriebenen Gleichungen mit Start ≥ 0 und y > 0 in einer Stadt, sodass R0 > 1 ist und mindestens eine der 3n Größen keinen Grenzwert hat.
- **`Valid`:** Mit μS > 0 bleibt nur der Fall „alle drei Sterberaten positiv“. Eine geschlossene Stadt kann sich nicht einschleichen.
- **`field`, ν = 0, g(y) = y:** ergibt genau x′ = μS(1 − x) + δz − xΣWy und so weiter. g ist für alle reellen y die Identität, auch für y < 0.
- **`R0`:** Ohne Impfung ist x₀ = 1, also Spektralradius von W_ij/(γ_j + μI_j).
- **`Solves`:** Ableitung für alle t ≥ 0, bei t = 0 einseitig. Werte für t < 0 spielen keine Rolle.
- **`infected`, `admissible`:** zusammen y_i > 0 in mindestens einer Stadt, alles ≥ 0. n = 0 ist damit ausgeschlossen.
- **Kein Grenzwert:** „kein Zustand“ meint alle Zustände, nicht nur zulässige. Das ist die stärkere Fassung.

**Verträglichkeit.** Aus `CounterexampleStatement` und `ThresholdTheorem` folgt, dass eine Stadt (Z) und (B) zugleich verletzt (`vertraeglich`). Im Netz ist das so: Für die Städte M ist (Z) falsch, in Lean für jedes K ≥ 10³² (`M_not_Z`). (B) ist dort bei K = 10³² falsch, exakt in Brüchen gerechnet: F\* ≈ 2,5·10⁶⁴, ε = 10³². Die Städte C erfüllen beide Bedingungen. Das Gleichgewicht ist im Grenzmodell linear stabil (größter Realteil −0,0012), wie der Satz es verlangt.

## 4. Das Zertifikat

Eigener Code (`zertifikat.py`), aus dem Pull Request stammt nur der Startwert für Newton. z und q sind Polynome vom Grad 26 auf 20 Teilstücken, gerechnet mit 200 Bit. V ist mit doppelter Genauigkeit gerechnet, A ist auf vier Stellen gerundet.

| Feld | gefunden | verlangt | Reserve |
|---|---|---|---|
| `τ_near` | 4,679·10⁻⁵ | ≤ 10⁻⁴ | 53 % |
| `range`, z unten / oben | 0,08170 / 1,50722 | 0,08 / 1,55 | 2,1 % / 2,8 % |
| `range`, q unten / oben | 0,95150 / 1,06533 | 0,92 / 1,08 | 3,4 % / **1,4 %** |
| `z_defect` / `q_defect` | 1,6·10⁻³⁴ / 1,7·10⁻³⁸ | ≤ 10⁻¹³ | beliebig klein zu machen |
| `z_close` / `q_close` | 1,3·10⁻³² / 1,4·10⁻³³ | ≤ 5·10⁻¹⁵ / 4·10⁻¹⁵ | beliebig klein zu machen |
| `speed` | 1,4282 | ≤ 1,5 | 4,8 % |
| `rate` | 1,5365 | ≤ 1,6 | 4,0 % |
| `V_le` | 2,4977 | ≤ 2,6 | 3,9 % |
| `V_defect` | 2,4·10⁻¹⁵ | ≤ 10⁻⁵ | beliebig klein zu machen |
| `A_le` | 2.749,2 | ≤ 3.600 | 24 % |
| `A_inv` | 0,0133 | ≤ 0,2 | 93 % |
| `not_const` | Verhältnis 18,4 | ≥ 1,01 | weit erfüllt |

Die übrigen Felder verlangen nur, dass die Kurven stetig sind, dass z′, q′, V′ ihre rechtsseitigen Ableitungen sind und dass V(0) = 1 ist. Stückweise Polynome mit genau passenden Anschlusswerten erfüllen das.

- **Zwischen den Gitterpunkten.** `range`, `speed` und `rate` sind an 1.000 Stellen je Schritt ausgewertet, `V_le` an 200. Der größte mögliche Zuwachs dazwischen ist 0,08 % bei z, 0,004 % bei q, je 0,004 bei `speed` und `rate` und 0,035 bei `V_le`. Alle Schranken halten auch damit.
- **Gegenprobe.** Ein anderer Löser in logarithmischen Koordinaten trifft die Endlage auf 6·10⁻¹³ und V(1) auf 10⁻¹⁰.
- **Falsche Eingaben fallen auf.** In die falsche Richtung gedreht fehlt es um 2,0, ohne Drehung um 1,2. Die Ruhelage z = q = 1 scheitert an `not_const` und daran, dass M dort nicht umkehrbar ist. `prev` ist wirklich j ↦ j − 1 mit 0 ↦ 199.

**Widerspruchsfrei?** Einen Widerspruch zwischen den Feldern sehe ich nicht, und die Zahlen sprechen klar dagegen. Den Beweis liefert erst ein fertiges Zertifikat in Lean.

## 5. Das Netz

- **Aufbau:** M_j wird nur von C_{j−1} angesteckt, C_j nur von M_j. Die Raten stimmen mit der Tabelle in `BEWEIS.md` überein. Alle sind positiv.
- **Exakt bei K = 10³²:** Mit den Kehrwerten von `aM` und `aC` als Zustand ist das Modellfeld genau null. R0² = (cK + 1)(K + 1)/K, also R0 ≈ 5,3·10¹⁴.
- **Echtes Modell in den ursprünglichen Gleichungen, 1.200 Unbekannte:** Start auf der Welle. Nach der Dauer τ ist der Zustand um ein Paar weitergerückt, bis auf diese Abweichung:

| K | 10³ | 10⁴ | 10⁵ | 10⁶ |
|---|---|---|---|---|
| Abweichung (log) | 8,7·10⁻³ | 8,7·10⁻⁴ | 8,7·10⁻⁵ | 8,7·10⁻⁶ |

Der Fehler fällt wie 1/K, wie der Beweis es behauptet. Ohne die Drehung ist der Abstand 1,2.

## 6. Bau und Kontrollen

Lokal, eigener Container, Lean 4.37.1, Projektdateien ohne Zwischenspeicher gebaut, nur Mathlib aus dem Speicher:

| Schritt | Ergebnis |
|---|---|
| `lake build SIRS Controls Challenge Solution` | 18.769 Schritte, ohne Fehler |
| Quelltextprüfung | bestanden. In den 14 neuen Dateien kein `sorry`, `native_decide`, `axiom`, `set_option` |
| Axiome von `counterexample_of_certificate_200` | nur `propext`, `Classical.choice`, `Quot.sound` |
| Kernprüfung (`leanchecker`) | alle 141 Module angenommen, die 14 neuen eingeschlossen |
| Kontrollen aus `check.sh verify` | alle falschen Beweise abgelehnt, „ALL CHECKS PASSED“ |

Die Kernprüfung lief Modul für Modul nebeneinander, der Rest mit dem Skript ohne diese Schleife. Skripte, Kontrollen und GitHub-Abläufe ändert der Pull Request nicht.

## 7. Nicht geprüft

- **Den Lean-Beweis Zeile für Zeile.** Gelesen habe ich Aussage, Zertifikat, Netz, `Main`, `Rotation` und `Newton`, die übrigen Dateien nur in Teilen. Dass der Beweis stimmt, stützt sich auf den Kern von Lean.
- **Den Handbeweis** in `BEWEIS.md`, bis auf die Tabelle der Raten und Befund 4.
- **Ob sich das Zertifikat in Lean mit erträglichem Aufwand prüfen lässt.**
- **`lake comparator`.** Er betrifft nur `Challenge.lean`, und dort steht der neue Satz nicht.
- **Neuheit** und ob Mathlibs Begriffe richtig definiert sind.

Nachrechnen: `code/pr-140/run_all.sh`, rund eine halbe Minute.
