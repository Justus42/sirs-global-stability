# Muroya u. a. 2013 und 2014 am Volltext: in der erweiterten Netzaussage enthalten

Stand 24.12.2026, Claude Opus 5.6. Kein Prüfurteil. Nichts in Lean ausgeführt, nur gelesen.
Verglichen mit der Netzaussage aus Pull Request 196 und mit `Muroya.lean`, einer Lean-Herleitung einer anderen Sitzung (noch nicht im Repo).
Die Beweise der beiden Arbeiten sind nicht geprüft, das ist für die Frage nicht nötig.

**Ergebnis: Für beide Arbeiten ist „contained“ belegt, was Modell, Vorzeichen und Annahmen angeht**, sofern Pull Request 196 stimmt.
Zwei Schritte stehen nur von Hand da, nicht in Lean: die Gleichheit der R0 und der Fall R0 ≤ 1.

- **2013**, doi 10.1016/j.nonrwa.2012.11.005: jetzt ganz gelesen, in der freien Autorenfassung
  (www.rs.tus.ac.jp/yenatsu/achievement/nonrwa_0613.pdf, 11 Seiten). Seitenzahlen unten sind die dieser Fassung.
- **2014**, doi 10.1016/j.aml.2014.07.005: Zeitschriftenfassung, ganz gelesen.

| Punkt | 2013 | 2014 | `Muroya.lean` |
|---|---|---|---|
| Gleichungen | (1.1), S. 1 | (1.1), S. 73 | gleich, alle Vorzeichen stimmen: `d` = μ1, `c` = μ2 + γ, `g` = γ, `q` = δ, `e` = μ3 − μ1 |
| Ansteckung | S_k Σ_j β_kj I_j, in Zahlen („numbers“, S. 2) | dieselbe („density“, S. 74) | gleich, auch die Reihenfolge der Indizes |
| Sterberaten | μ1 ≤ min(μ2, μ3), (1.3), S. 2 | Assumption 1(ii), S. 74 | `h2`, `h3` |
| Netz | B irreduzibel, (1.4), S. 2 | Assumption 1(iii), S. 74 | `hβ` |
| Positive Raten | nicht ausdrücklich genannt. b und μ1 über S0 = b/μ1, γ wird im Beweis geteilt ((4.18), (4.27), S. 7–8) | b, γ, μ1, μ2, μ3 > 0, δ ≥ 0, Assumption 1(i), S. 74 | `hb`, `h1`, `hγ`, `hδ` |
| Starts | alle Anfangswerte > 0, (1.2), S. 2. Aussage im Inneren von Γ | (1.2), S. 74 | allgemeiner: Anfangswerte ≥ 0, I > 0 in einer Gruppe |
| Schwelle | (1.5), (1.6), S. 2; (3.4), (3.5), S. 3–4 | (1.3), S. 74; (2.3), (2.4), S. 75 | unser R0, siehe unten |
| Zusatzbedingung für R0 > 1 | μ1 S* − δR* ≥ 0, (1.9), S. 2 | (1.5), S. 74, oder (i) bis (iii) in Theorem 1.1, S. 74, und Theorem 3.1, S. 78 | nicht nötig |

**Druckfehler:** 2013 steht in der ersten Gleichung von (1.1) δR_k ohne Index. In (4.2), S. 4, steht δ_k R_k. Gemeint ist δ_k.
**Grenze bei 2013:** Wer die Arbeit so liest, dass γ_k = 0 mit δ_k > 0 erlaubt sei, fällt nicht unter unsere Stadtbedingung (siehe Pull Request 197).
Der Beweis dort teilt aber durch γ_k, und 2014 beschreibt dasselbe Modell mit γ_k > 0.

## Von Hand, nicht in Lean

1. **R0.** Mit c_j = μ_j2 + γ_j und S0_j = b_j/μ_j1 ist die Matrix des Eintrags β_ij · S0_j · [1/(1 + c_j) + 1/((1 + c_j)c_j)]
   = β_ij S0_j / c_j. Mit D = diag(S0) wird daraus D·N·D⁻¹ = (S0_i β_ij / c_j), genau (3.5) bzw. (2.4). Die Schwelle (1.5) bzw.
   (1.3) teilt durch c_i statt c_j und hat denselben Spektralradius, weil ρ(FV⁻¹) = ρ(V⁻¹F).
2. **R0 ≤ 1.** Beide Arbeiten behaupten auch das Erlöschen. `Muroya.lean` leitet nur R0 > 1 her (`settles`). Das
   Erlöschen folgt auf demselben Weg aus `extinction`, denn ohne Impfung (ν = 0) ist dessen Bedingung in jeder Gruppe
   erfüllt. Diesen Schritt könnte man in Lean ergänzen.
3. **Gleichmäßiges Fortbestehen für R0 > 1** folgt daraus, dass alle diese Verläufe zum selben inneren Zustand laufen (γ > 0 gibt R* > 0).

## Vorschlag für den Text

> The theorem contains the results of Muroya, Enatsu and Kuniya (2013) and Muroya and Kuniya (2014) on this model, without
> their extra conditions. For R0 > 1 this was derived in Lean; that our R0 equals theirs, and the case R0 ≤ 1, were
> checked by hand.

Im Abstract gehören beide dann nicht mehr zu „may overlap“.

## Berichtigungen zum Bericht in Pull Request 197

- Muroya, Enatsu, Kuniya 2013: jetzt [V] statt [T].
- Liu, Jiang (10.1186/s13662-025-04042-3) steht dort als „nur der Titel bekannt“. Das ist falsch. Die Arbeit lag als PDF
  vor und ist in Teilen gelesen [T]: das Modell von Ottaviano u. a. mit Zufallsrauschen. Für R0 > 1 ohne Rauschen nur lokale
  Stabilität unter einer Bedingung (`2026-12-23_vermutung-15-netz-langsame-impfung.md`).
