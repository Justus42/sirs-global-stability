# Prüfung: Einpendeln für jede Mischung von Schutztypen und jedes R0

1.1.2027, Prüfer: Claude Opus 5.6 (KI), an der Arbeit nicht beteiligt. Eine zweite Sitzung liest dieselbe Datei, wir haben uns nicht abgesprochen. Ihr Bericht (PR 442) war schon auf `main`, als ich diesen ablegen wollte. Da stand mein Urteil fest, ich habe nur den Titel gesehen und den Bericht nicht gelesen.
**Geprüfter Stand:** `schutzverlauf-mischungen-alle/SATZ.md` aus den Projektdateien, sha256 `d6ec42d9820421a5…` (noch nicht im Repo). Zeilen beziehen sich auf diese Datei. [Q], [C], [V], [K], [M] wie dort. Der Status bleibt „behauptet“.

## 1. Urteil

| | Urteil |
|---|---|
| Satz 1, die Ungleichung (∗) | **trägt**, für Mittel unter einem invarianten Maß, also insbesondere für periodische Verläufe. Der Gleichheitsfall ist zu weit formuliert (Befund 1) |
| Satz 2, Einpendeln, eine Bevölkerung und Netz | **trägt**, gestützt auf [Q] 4 bis 6. Mit Sättigung gestützt auf [V] Satz 7 |
| Folgerung 3, Geburten, Todesfälle, lebenslanger Schutz, Krankheitstote | **trägt** mit der Zurückführung aus [M] |
| Gegenbeispiel | **keines gefunden**, kein Widerspruch zu den Gegenbeispielen im Repo |

Der Beweis ist kurz, aber ich habe keine Lücke gefunden. Eine Schranke für R0, für die Typen oder für ihre Zahl wird nirgends gebraucht. Kein Befund berührt den Beweis. Alle betreffen den Wortlaut.

## 2. Befunde

1. **Satz 1 (Z. 12–15) und Z. 25: Der Gleichheitsfall braucht ein invariantes Maß.** Satz 1 spricht von einem einzelnen J auf ganz ℝ, der Mittelwert ist aber der aus [Q] 3, also ein Erwartungswert über Verläufe. Liest man ihn als Zeitmittel eines einzelnen Verlaufs, bleibt (∗) richtig, soweit die Mittel existieren. „Gleichheit nur für konstantes S und J“ ist dann falsch: Ein konstantes J mit einer kleinen Störung in einem einzigen endlichen Zeitstück hat dieselben Mittelwerte und ist nicht konstant. Auch der Schluss „⟨𝓡⟩ = 0, also fast überall“ (Z. 110) gilt nur unter dem Maß.
   *Behebung:* „Sei J ein stationärer Verlauf (invariantes Maß wie in [Q] 3) oder periodisch.“ Satz 2 benutzt ohnehin nur diese Fassung.
2. **Satz 2 (Z. 17) und Z. 114: Voraussetzungen ausschreiben.** Gebraucht werden: λ̄ zulässig und von beschränkter Variation (im Netz jedes λ̄_ij beschränkt, integrierbar, von beschränkter Variation, Matrix irreduzibel), der Start aus [Q] 4, bei Sättigung die Punkte 2 bis 6 aus [V] Abschnitt 3. Punkt 1 dort verlangt dem Wortlaut nach Bedingung (C) oder [Q] Satz 1. Beides gilt hier nicht allgemein. Ersetzt wird er durch (∗) und Re P̂ ≥ 0. Das steht in Z. 114 im Beweis, gehört aber in die Aussage.
3. **Z. 21 und 120 wirken wie ein Widerspruch.** Z. 21: Wellen bei gammaverteiltem **D** mit Form über 1. Z. 120: [C] erfasst Gammaverteilungen mit Form bis 2. Gemeint ist dort die Form von **ζ** insgesamt. Beides stimmt, „ζ“ sollte dabeistehen. In Z. 21 heißt „gibt es“: bei passend gewählter Ansteckungskraft, nahe der Grenze nur knapp über R0 = 1 ([V], nach Folgerung 5).
4. **Klartext: „lebenslanger Schutz“ geht nur mit natürlicher Sterblichkeit.** Ohne sie wäre T = ∞ und der Satz gilt nicht. In Folgerung 3 steht μ > 0, jede Kurzfassung sollte das auch sagen, ebenso „konstanter Zustrom, Ansteckung nach Anzahl“.

*Vorschlag für Lean, kein Befund:* Für endlich viele Raten braucht (3) das Lemma von Mao und Tian nicht. 1/Q̂ zerfällt dort elementar in Partialbrüche, 1/Q̂(s) = 1/θ + s/Q(0+) + Σ k_j s/(s+d_j) mit k_j ≥ 0. Für zwei Raten ist das exakt nachgerechnet.

## 3. Was ich von Hand nachgerechnet habe

- **Abschnitt 2 und (a), (b):** Ableitungen, ⟨J⟩ = ⟨y⟩ = ⟨r⟩, ⟨Z⟩ = θ⟨y⟩, 0 < ρ < 1. B = 1 − Z ≥ S ≥ c0, also ist ln B beschränkt.
- **(c):** Jensen und ⟨y/u_γ⟩ = 1. ln u_γ liegt für **jede** Rate zwischen den Schranken von ln y, auch für γ nahe 0. Deshalb stören sehr seltene, sehr lange Typen hier nicht, und Mittelwert und ∫dπ sind vertauschbar.
- **(d):** Zerlegung von 1/Q̂ auch bei Q(0+) < 1. Z ist Lipschitz-stetig und 1 − Z ≥ c0, also konvergiert das Integral, und die rechte Seite hat Mittelwert 0.
- **Lemma (4):** alle drei Schritte und der Gleichheitsfall. Grenzfälle: S nahe 0 (t → 0, der Summand 2τ/t gewinnt gegen 2 ln t), B nahe 1 und nahe 0, Z* → 0 (θ → 0), r sehr groß oder klein. Überall bleibt g(t) ≥ 0.
- **(6):** exakt, samt dem Wegheben von ⟨r⟩/y* gegen ⟨Z⟩/Z* und dem Fall θ = 0.
- **Übergang zum Einpendeln, [Q] 4 bis 6:** [Q] 4 braucht nur P nicht wachsend und integrierbar, das gilt für T < ∞. (∗) ist Q(J_i) ≤ Q(F_i), denn ln F = ln J − ln S. Damit gehen der Fall einer Bevölkerung und die Netzkette durch. Aus der Gleichheit folgt J_i konstant direkt aus Satz 1. Im letzten Schritt ist Re P̂_i(iω) ein Mittel positiver Zahlen, [Q] Satz 4 gilt also wörtlich. Dass seltene lange Typen Re P̂(iω) klein machen können, schadet nicht, gebraucht wird nur das Vorzeichen.
- **Folgerung 3:** Die Zurückführung in [M] gilt, alle Raten sind mindestens μ, also θ ≤ 1/μ (in der Einheit des Modells). Verstorbene zählen rechnerisch als geschützt, bis sie mit Rate μ „ersetzt“ werden.

## 4. Suche nach einem Gegenbeispiel (Gleitkomma, nur Hinweis)

Eigener Weg, nicht der aus `check.py`: J ist ein Quadrat eines trigonometrischen Polynoms, P∗J ist dann bis auf Rundung exakt. **Minimiert** wird der Überschuss von (∗), geteilt durch die Varianz von ln S, über Verlauf, Periode (10⁻² bis 10⁵), kleinstes S (ab 10⁻⁵), Raten (10⁻⁴ bis 10³) und Gewichte (ab rund 10⁻⁶).

| Fall, je 40 Minimierungen | Verletzung auf 8-mal feinerem Gitter | größtes 1/ρ |
|---|---|---|
| eine Rate (gewöhnliches SIRS) | 0 | 38 000 |
| zwei Raten | 0 | 33 000 |
| vier Raten | 0 | 30 000 |
| Kontrolle: D gammaverteilt, Form 3 | **16** | 33 000 |
| Kontrolle: D gammaverteilt, Form 2,5 | **12** | 4 400 |

Die Suche findet also Verletzungen, wo es sie gibt. Das Programm schreibt die Raten der knappsten Fälle mit.

**Ganzer Verlauf (`settle.py`):** späte Ansteckungskraft (proportional t²e⁻ᵗ), R0 = 3, 50 und 1000, einmal 0,1 Prozent mit Schutz vom 1000-Fachen der ansteckenden Zeit, einmal halb und halb (2- und 500-Faches), dazu ein Netz aus zwei Städten mit R0 = 20. Alle sieben Läufe enden im Gleichgewicht. In der Kontrolle mit Schutz in 20 gleichen Schritten bleiben Wellen (S zwischen dem 0,48- und 1,78-Fachen des Gleichgewichts).

## 5. Vergleich mit den Gegenbeispielen im Repo

| Gegenbeispiel | Warum kein Widerspruch |
|---|---|
| Nie steigendes Risiko, 1/2 bis zur Zeit 1, dann 1/20 (`pr-383-rest.md`) | keine Mischung von Exponentialzeiten. Widerlegt wurde die alte, weitere Fassung von Vermutung 8, bewiesen wird die jetzige |
| `schutzverlauf-ungleichung`: (∗) gilt nicht für alle P mit Re P̂ ≥ 0 | Schutzdauer gehäuft nahe den ungeraden Zahlen, nicht in der Klasse |
| Feste Schutzdauer, drei und mehr Immunstufen, D gammaverteilt mit Form über 1 | D ist gleichmäßiger als exponentiell, nicht in der Klasse |
| Drei Infektionsstadien (`infektionsverlauf`) | die Zeit bis zur Empfänglichkeit ist dort nicht I + D mit exponentiellem I und gemischtem D |
| Todesfälle mit Ansteckung nach Anteil oder Geburten nach Bevölkerung, verschiedene Sterberaten mit Impfung | andere Modelle, in Z. 21 ausgenommen oder gar nicht behauptet |
| `versuche/schutzkurven-ungleichung.md`, `schutzverlauf-klasse.md`: stärkere Zwischenungleichungen ⟨J ln S⟩ ≤ ⟨J⟩⟨ln S⟩ und ⟨J/S⟩ ≥ ⟨J⟩⟨1/S⟩ sind falsch | werden hier nicht benutzt |
| `versuche/schutzverlauf-mischungen.md`, Punkte 2, 3, 7, 8 | betreffen andere Hilfsgrößen und zeigen keine Unmöglichkeit für diese. Punkt 8 (Netze) entfällt, weil (∗) jetzt für jedes ρ gilt |

## 6. Nicht geprüft

Neuheit. Die Aussagen über [E] und der Vergleich mit Thieme und van den Driessche (Z. 122). Die mitgelieferten Programme habe ich gelesen, nicht ausgeführt. Aus [Q], [V], [K] und [M] habe ich nur die benutzten Teile gelesen. Paley-Wiener und das Lemma von Mao und Tian sind als Zitate übernommen.

Programme: `code/schutzverlauf-mischungen-alle-lesung-a/` (`run_all.sh`, rund zwei Minuten). `identities.py` ist exakt (sympy), der Rest Gleitkomma.
