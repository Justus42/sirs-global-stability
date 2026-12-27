# Prüfung von Pull Request 383, zweiter Teil: neuer Beweis von Satz 7, Abschnitte 4 bis 6, Rangliste, Programme

27.12.2026, Prüfer: Claude Opus 5.6 (KI), andere Sitzung als der Verfasser. Erster Teil: `pr-383.md`.
**Geprüfter Stand:** `fe9bf3a` (`fe9bf3a1732e06ae6734e939147b07d4294792bc`), `verallgemeinerung/schutzverlauf-verstaerkung/` (SATZ.md sha256 `3636daba…`) und `versuche/schutzverlauf-verstaerkung.md`.

## 1. Urteil

- **Satz 1, 2, Folgerungen, Satz 7:** keine Einwände mehr. Die Befunde aus `pr-383.md` und `pr-386.md` sind richtig eingearbeitet, der neue Beweis von Satz 7 ist vollständig aufgeschrieben. Sein Übertragungsschritt stammt von mir, für ihn zählt die Lesung der dritten Sitzung (`pr-386.md`), nicht meine.
- **Vermutung 8 ist so, wie sie dasteht, falsch.** Ein nie steigendes Risiko genügt nicht. Abschnitt 2 gibt ein Gegenbeispiel. Die gemeinten Fälle (Mischungen von Exponentialzeiten, Gammaform unter 1, Krankheitstote) sind davon **nicht** betroffen und bleiben offen.
- **Programme:** Alle laufen, alle acht Ergebnisdateien kommen Byte für Byte wieder heraus (gut eine Minute). Die Zahlen in den Texten passen dazu.

## 2. Vermutung 8: Gegenbeispiel

Der Text sagt: „Bedingung (b) gilt hier immer, das Gleichgewicht ist also stets lokal stabil.“ Das stimmt nicht.

**Beispiel.** I exponentiell mit Rate c = 1/4. D hat das Risiko 1/2 bis zur Zeit 1 und danach 1/20. Das Risiko steigt nie, E ζ ≈ 16,9. Dann ist

```
E sin(ωζ) = −0,002079870…  < 0   bei ω = 9/2 .
```

Gerechnet mit Intervallarithmetik aus der geschlossenen Form, unabhängig bestätigt durch Simulation von 20 Millionen Werten (−0,00210 ± 0,00016). Also ist Re P̂(iω) < 0. Nach **Satz 2 desselben Textes** gibt es damit für jedes R0 von 1 bis zu einer Grenze (1,33 bei der günstigsten Frequenz) eine zulässige Ansteckungskurve mit Dauerwellen, und (∗) ist verletzt, denn (∗) lässt nur konstante Lösungen zu. Drei solche Wellen sind ausgerechnet (`code/pr-383/decreasing_risk.py`, Restfehler unter 10⁻¹⁵).

**Kein Randfall.** Mit c = 1, Risiko 1/10 bis zur Zeit 1 und danach 1/1000 reicht die Spanne bis R0 ≈ 25. In allen 32 gerechneten Fällen, in denen das Risiko zur Zeit 1 auf ein Zehntel oder ein Hundertstel fällt, ist (b) verletzt.

**Woran es liegt.** Mit ζ = I + D ist

```
Re P̂(iω) = c·( E cos(ωD) + c·Re P̂_D(iω) ) / (c² + ω²) .
```

Re P̂_D ≥ 0 gilt bei nie steigendem Risiko, E cos(ωD) ≥ 0 aber nicht. Für kleines c entscheidet E cos(ωD). (b) gilt genau dann für **jede** Rate c, wenn E cos(ωD) ≥ 0 für alle ω ist.

**Was bleibt.** Ist D eine Mischung aus Exponentialzeiten (endlich oder unendlich vielen, D = 0 als Grenzfall erlaubt), dann ist E cos(ωD) ein Mittel von γ²/(γ²+ω²) ≥ 0, und (b) gilt für jedes c. Dazu gehören die Gammaformen m ≤ 1, alle sechs gerechneten Mischungen und die Fälle mit Krankheitstoten (dort nach Einrechnung der Sterblichkeit). Für sie ist die Vermutung weiter offen, die Suche in `star6.py` betrifft genau sie. [Q] Satz 2 ist nicht betroffen: Er verlangt zusätzlich, dass e^{ct}λ̄(t) nie fällt. Das Beispiel zeigt, dass man diese Bedingung bei nie steigendem Risiko nicht einfach weglassen kann.

## 3. Befunde

**Vor dem Mergen: 1 bis 3.**

1. **Vermutung 8 neu fassen.** Statt „mit nie steigendem Risiko, den Schutz zu verlieren“: „**D eine Mischung aus Exponentialzeiten** (D = 0 mit positiver Wahrscheinlichkeit erlaubt), **T = E ζ < ∞**“. „D = ∞“ ist nur zusammen mit Sterblichkeit sinnvoll: Ohne sie ist T = ∞, und die Infektion kann nicht bleiben. Der Satz „Bedingung (b) gilt hier immer“ ist dann richtig, mit der Formel oben als Begründung. Das Gegenbeispiel gehört dazu, auch in `versuche/`.
2. **`BERICHT.md`, Empfehlung 2.** „Das passt zu einem Risiko, das mit der Zeit fällt, wie in der Vermutung verlangt“ stimmt dann nicht mehr. Vorschlag: „Das passt zu einem Risiko, das mit der Zeit fällt. Die Vermutung verlangt mehr, nämlich eine Mischung aus Exponentialzeiten. Ein plötzlicher Abfall des Risikos kann Wellen erlauben.“
3. **`BERICHT.md`, Empfehlung 2, „manche kurz, manche lange“.** Das gilt nur, wenn die Schutzdauer in jeder Gruppe exponentiell verteilt ist. Bei zwei **scharfen** Schutzdauern gibt es Wellen. Nevermann und Gros, im Text schon zitiert, rechnen das im Anhang („two-step kernel“) und finden stabile Wellen sogar dort, wo das Gleichgewicht lokal stabil ist. Ein Halbsatz genügt.
4. **(klein) Teilergebnis in Abschnitt 4.** Ich habe die Skizze nachgerechnet, sie trägt (Lemma 1 aus [C] je Summand mit x = 1 − X_k, X_k = (1+B_k)⁻¹Z). „Aber nicht die Mischungen“ ist zu stark: [C] Beispiel 3 enthält einen Teil davon. Besser: „aber nicht alle Mischungen“.
5. **(klein) `star6.py`, Kontrolle I = 0,05 mit Form 1,5.** „Sie liegt bei kürzeren Perioden, als die Suche abdeckt“: Die stärkste Verletzung von (b) liegt bei Periode 0,14·T, gesucht wird ab 0,2·T. Sehr schwach verletzt ist (b) aber schon ab 0,26·T. Besser: „die deutliche Verletzung liegt bei kürzeren Perioden“.

## 4. Was ich sonst nachgesehen habe

| Angabe | Ergebnis |
|---|---|
| `cvlp`, `checks`, `wave`, `r0_range`, `lp1`, `star6`, `threshold_*` | Ergebnisse gleich, Text passt. Die R0-Grenzen und Wellen stimmen mit meinem eigenen Code überein (`pr-383.md`) |
| `lp1.py` | Der Ansatz ist richtig hergeleitet (Vorzeichen des Gliedes mit φ, Risiko zwischen h und H). „Kein Zertifikat“ gilt für diese Bauart und auf dem Gitter, so steht es da |
| Tabelle „Realistische Größen“ | stimmt mit `threshold_table.txt` überein. Die Stichproben mit exakten Polynomen (`threshold_check.txt`) passen dazu |
| Abschnitt 5, Kette der Momente | nachgerechnet, stimmt |
| Hall u. a. 1991, Townsend u. a. 2021, COVID-19 Forecasting Team 2023, Thieme und Yang 2002 | Abstracts bei PubMed gelesen, richtig wiedergegeben. Schwankungen unter der Lognormal-Annahme: 115 Prozent, bei den Erkältungsviren 49 bis 75 Prozent |
| Gonçalves u. a., Nevermann und Gros, El Khalifi und Britton | arXiv-Fassungen durchgesehen, richtig wiedergegeben, siehe Befund 3 |
| `versuche/` | passt zu den Texten |

**Grenzen.** `star.py` und `star2.py` habe ich gelesen, aber nicht laufen lassen, der Text nennt sie verworfen. Die in der Literaturliste als ungelesen geführten Arbeiten habe ich auch nicht gelesen.
