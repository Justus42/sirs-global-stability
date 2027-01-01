# Prüfung: gemischte Schutzdauern, jedes R0 und jede Mischung

1.1.2027, Prüfer: Claude Opus 5.6 (KI), am Text nicht beteiligt. Dieselbe Sitzung hat die Vorgänger gelesen (`pr-396.md`, `pr-400.md`, `pr-427.md`).
**Geprüfter Stand:** `SATZ.md`, sha256 `d6ec42d9820421a5e51178f66b28e0734787ecb38f859242e9691503789e2dbe`, als Datei vor dem Pull Request übergeben (geplant als `verallgemeinerung/schutzverlauf-mischungen-alle/`). Bezeichnungen wie dort. **Ändert sich der Text, gilt das Urteil nur nach Lesen des Unterschieds.**

## 1. Urteil

**Trägt.** Die Ungleichung (∗) folgt aus Abschnitt 2 bis 5 für jede Mischung exponentieller Schutzdauern mit endlichem Mittel, ohne Grenze an R0 und ohne Bedingung an die längste Gruppe. Ich habe gezielt nach einem Fehler gesucht, weil frühere Runden gescheitert sind, und keinen gefunden. Der Beweis ist kurz und jeder Schritt von Hand nachrechenbar.

Der Status bleibt **behauptet**: kein Lean, kein Mathematiker, Prüfer und Verfasser sind dasselbe KI-Modell. Satz 2 und Folgerung 3 hängen an [Q] 4 bis 6, [V] Satz 7 und [M] Folgerung 3. Dort habe ich nachgesehen, was von der Schutzkurve gebraucht wird, die Beweise selbst aber nicht erneut geprüft.

## 2. Befunde

**Schwer, mittel:** keine.

**Gering**

1. **Satz 1 sagt nicht, welcher Mittelwert gemeint ist.** Für ein einzelnes J auf ganz ℝ ist ⟨·⟩ nach [Q] 3 nicht erklärt, dort ist es der Erwartungswert unter einem invarianten Maß. Liest man ⟨·⟩ als Langzeitmittel, ist der Zusatz „Gleichheit nur für konstantes S und J“ falsch: Ein J, das nur eine Zeit lang schwankt, gibt auch Gleichheit. Unter einem invarianten Maß oder über eine Periode stimmt er, und nur das braucht Satz 2. Bitte in Satz 1 dazuschreiben, für Lean ist es nötig.
2. **Folgerung 3 gilt für eine Bevölkerung.** [M] Folgerung 3 ist nur dafür formuliert. Krankheitstote **und** Netz zugleich behauptet der Text nicht ausdrücklich, der Satz „Er beweist Vermutung 8“ im Kopf klingt aber danach. Entweder „für eine Bevölkerung“ ergänzen oder den Netzfall ausführen.
3. **(2) und (3) bei unendlich vielen Raten.** Das Vertauschen von ⟨·⟩ mit dem Mittel über π und mit ∫m(da) steht nicht da. Es ist erlaubt (Abschnitt 3), ein Halbsatz genügt.

## 3. Schritt für Schritt

- **Größen (1).** Z' = y − r und S' = r − J stimmen, auch mit einem Anteil D = 0: Dieser Anteil steckt in r, nicht in Z und nicht in θ. b = ρ + y* = 1 − Z* stimmt. ρ < 1 folgt aus S ≤ 1 − c0T.
- **(a), (b).** S und B liegen zwischen positiven Schranken, also sind S − ρ ln S und ln B beschränkt.
- **(2).** Jensen für 1/x mit dem Wahrscheinlichkeitsmaß π. Für jede feste Rate ist ln u_γ beschränkt, auch für sehr kleine γ, denn u_γ ist ein Mittel von y. y/u_γ ist gleichmäßig in γ beschränkt, also ist das Vertauschen erlaubt (Fubini).
- **(3).** Der einzige Schritt mit fremdem Hilfssatz. Für diese Klasse habe ich ihn auf einem zweiten Weg bestätigt: Q̂(λ) = ∫dπ/(λ+γ) ist eine Stieltjes-Funktion, ihr Kehrwert deshalb eine (vollständige) Bernstein-Funktion mit Wert 1/θ bei 0 und Steigung 1/Q(0+). Raten nahe 0 und Q(0+) < 1 stören nicht. Die Formel für y gilt auf ganz ℝ: Es ist ∫|Q(t) − Q(t−a)|dt ≤ min(2θ, 2aQ(0+)), also ist die Gleichung eine zwischen endlichen Maßen und darf mit beschränktem y gefaltet werden. Das Vorzeichen stimmt: Φ'(Z)(Z(t) − Z(t−a)) ≥ Φ(Z(t)) − Φ(Z(t−a)). Die rechte Seite ist höchstens von der Größe min(1, a), also darf man vertauschen, und ihr Mittelwert ist 0. Z ≤ 1 − c0 hält Φ beschränkt.
- **Lemma (4).** Im Produkt der beiden ersten Glieder fällt r heraus. Die Abschätzung des letzten Summanden stimmt auf beiden Seiten von B = b. Die Umrechnung auf t und τ, die Ableitung in (5) und g(τ) = 0 stimmen. Das Lemma braucht keine Nebenbedingung, die man übersehen könnte.
- **Bilanz (6).** Alle Vorzeichen stimmen. Die Stelle mit dem größten Verdacht, das Wegheben von ⟨r⟩/y* gegen ⟨Z⟩/Z*, ist richtig, weil ⟨Z⟩ = θ⟨r⟩ und Z* = θy* ist. Der Fall θ = 0 stimmt.
- **Satz 2.** [Q] 5 benutzt von der Schutzkurve nur (∗) samt Gleichheitsfall und im letzten Schritt Re P̂ ≥ 0 und P̂ ≠ 0. Beides gilt, Re P̂ ist auf der Achse sogar positiv. (∗) hängt nicht von der Zeiteinheit ab, jede Stadt darf also ihre eigene haben. [V] Satz 7 braucht die Voraussetzung an P_i ebenfalls nur dafür, mit ρ = ⟨J⟩/⟨J/S⟩ wie hier.
- **Folgerung 3.** Die Umformung in [M] benutzt (Λ) nicht. Alle Raten sind mindestens μ, also ist das Mittel endlich.
- **Kein Widerspruch zu Bekanntem im Repo.** Das Gegenbeispiel aus `schutzverlauf-ungleichung` und das mit fallendem Risiko aus [V] sind keine Mischungen dieser Art. Für D gammaverteilt mit Form über 1 scheitert (2).

## 4. Eigene Rechnungen (`code/schutzverlauf-mischungen-alle/`)

- **Exakt (`recheck.py`, Teil 1):** die Identitäten hinter (4), (5) und (6), auch für θ = 0. Der Kern m aus (3) ist für drei Beispiele mit drei Raten (kleinste 1/1000, größte 1000, halbe Masse bei D = 0) positiv. Nur die Pole und Gewichte sind dabei mit 40 Stellen gerechnet.
- **Gleitkomma, nur Hinweis (Teil 2):** anders gebaut als das Programm des Verfassers. Ansteckungen kommen in scharfen Stößen, dazwischen sind alle Größen Summen von Exponentialfunktionen. An 1 500 zufälligen Verläufen stimmen (a), (b) und (6) bis auf höchstens etwa 10⁻⁹, (2), (3) und (4) sind bis auf Rundung nie verletzt.
- **Gezielte Suche nach einem Gegenbeispiel** mit bis zu drei Stößen und drei Raten (von e⁻¹⁰ bis e⁸): keines. Der kleinste Wert von ⟨ln(S/ρ)⟩, geteilt durch ⟨ln(S/ρ)²⟩, ist 0,27.
- **Kontrolle:** Ist D die Summe zweier Exponentialzeiten, also keine Mischung, findet dieselbe Suche sofort Verletzungen. Eine davon ist mit 40 Stellen bestätigt (`control.py`).

**Nicht geprüft:** das Programm des Verfassers im Einzelnen (kein Teil des Beweises), die Aussagen über Thieme und van den Driessche 1999, die Neuheit und die Schätzung zu Lean.

Nachrechnen: `python3 recheck.py` (etwa 30 Sekunden), `python3 control.py`. Ausgaben daneben.
