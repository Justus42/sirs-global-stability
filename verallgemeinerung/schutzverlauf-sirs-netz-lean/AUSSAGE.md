# Aussage: Das gewöhnliche SIRS mit beliebigem Ansteckungsverlauf pendelt sich auch im Netz ein

Stand 27.12.2026, Claude Opus 5.6 (KI). Datei: `lean/SIRS/InfectionNetwork/Statement.lean`. Die Aussage hat eine andere Sitzung gelesen (Bericht: `../../pruefungen/schutzverlauf-sirs-netz-lean-aussage/`), danach wurden nur zwei Erklärungen berichtigt (`nextGen` und Start mit Infektion). Der Beweis steht in Lean in `lean/SIRS/InfectionNetwork/`, der Weg in `BEWEIS.md`. Eine dritte Sitzung hat Beweis und Beweisweg geprüft und am Lean-Code nichts zu ändern gefunden (PR 382, `../../pruefungen/schutzverlauf-sirs-netz-lean.md`). Danach hat sie den Kopf `dc20ed1` von PR 392 mit ihren Prüfsummen abgeglichen. Der volle GitHub-Lauf dort ist grün, gemergt als `5566a12`. Status **geprüft**. Die Fassung für eine Bevölkerung: `../schutzverlauf-sirs-lean/AUSSAGE.md`. Handbeweis: `../schutzverlauf-sirs/SATZ.md`, Folgerungen 2 und 3 (Status behauptet). Neuheit wird nicht behauptet.

## Modell

Endlich viele Städte. In jeder Stadt gilt genau das Modell für eine Bevölkerung, mit **eigenen** Raten `c i`, `d i` für die beiden Schutzabschnitte und eigener Sterberate `m i ≥ 0`. Neu ist nur, wer wen ansteckt:

- **`lam i j a`** ist die mittlere Ansteckungskraft eines Menschen aus Stadt `j` auf Stadt `i`, zur Zeit `a` nach seiner Ansteckung. Jedes Paar von Städten darf seinen eigenen, beliebigen Verlauf haben, auch `i = j`.
- **Zulässig** heißt für jedes Paar dasselbe wie bei einer Bevölkerung: messbar, nicht negativ, beschränkt, und Schluss spätestens mit dem Ende des eigenen Schutzes (Schutz der Stadt `j`, aus der der Ansteckende kommt).
- **Ansteckungskraft** in Stadt `i`: `F i t` = Beitrag `F₀ i t` der vor der Zeit 0 Angesteckten, plus die Summe über alle Städte `j` der dort später Angesteckten.
- Niemand zieht um. Gerechnet wird mit Anteilen je Stadt, verschiedene Einwohnerzahlen stecken in `lam`.

**R0** ist der Spektralradius der Matrix `nextGen`. Bei gleich großen Städten sagt ihr Eintrag `(i, j)`, wie viele Menschen in Stadt `i` ein Mensch aus Stadt `j` ansteckt, wenn sonst alle empfänglich sind. Sonst ist es diese Zahl mal Größe von `j` durch Größe von `i`. Auf R0 hat das keinen Einfluss.

**Irreduzibel** heißt: Von jeder Stadt kann die Infektion auf Umwegen in jede andere gelangen.

**Start:** in jeder Stadt ein Start wie bei einer Bevölkerung. **Start mit Infektion:** In mindestens einer Stadt ist `F₀` nicht fast überall 0, es kommt dort also Ansteckung an. Wo die Angesteckten selbst wohnen, spielt keine Rolle. Nur wenn `F₀` in allen Städten fast überall 0 ist, wird nie jemand angesteckt.

## Aussagen

> **`ExactlyOneCourse`.** Zu jedem Start gibt es genau einen Verlauf für alle Zeiten t ≥ 0. Nichts wird je negativ. Das Netz muss dafür nicht irreduzibel sein.

> **`EndemicLevel`.** Ist das Netz irreduzibel und R0 > 1, gibt es genau ein Gleichgewicht mit Infektion. Dort ist die Infektion in jeder Stadt, und in jeder Stadt gibt es Empfängliche.

> **`Settling` (Hauptsatz).** Ist das Netz irreduzibel und R0 > 1, läuft für alle zulässigen Ansteckungsverläufe jeder Verlauf mit Infektion in mindestens einer Stadt in dieses Gleichgewicht, in jeder Stadt: beide geschützten Anteile und die Ansteckungskraft, damit auch der empfängliche Anteil.

Dazu drei Kontrollen:

- **`OnePopulation`:** Mit einer einzigen Stadt ist es genau das Modell für eine Bevölkerung: dieselben Voraussetzungen, dasselbe R0, dieselben Verläufe, dasselbe Gleichgewicht.
- **`ConstantCourse`:** War auch die Vergangenheit im Gleichgewicht, bleibt der Verlauf konstant dort.
- **`ExampleTheorem`:** Zu allen Raten und jeder Matrix ohne negative Einträge gibt es ein zulässiges Netz, das sie als `nextGen` hat, mit beliebig langer Latenz für jedes Paar. Die Voraussetzungen sind also nicht leer.

## Unterschiede zur Fassung für eine Bevölkerung

- `lam i j` und die Rechnung mit Sterblichkeit werden über `link i j` direkt aus `SIRS/InfectionAge/Statement.lean` übernommen, ebenso der Start.
- Für das Gleichgewicht gibt es im Netz keine Formel. Deshalb steht in `Settling` „das Gleichgewicht mit Infektion“, und `EndemicLevel` sagt, dass es genau eines gibt.
- Beim Gleichgewicht wird im Netz verlangt, dass kein Anteil negativ ist. Bei einer Bevölkerung war das nicht nötig.
- `MeanDuration` und `ProtectedFraction` werden nicht wiederholt. Sie betreffen nur den Schutz in einer Stadt.

## Unterschiede zum Handbeweis

- **Geburten und Todesfälle** sind mit `m i ≥ 0` enthalten. Der Handbeweis deckt „in keiner Stadt“ (Folgerung 2) und „in jeder Stadt“ (Folgerung 3), aber **nicht ausdrücklich eine Mischung** beider. Der Beweis braucht dafür nichts Zusätzliches (unten).
- Wie bei einer Bevölkerung: `lam` ist nur messbar, und es dürfen anfangs alle geschützt sein, auch bei `m i = 0`. `F₀` darf auch von außen kommen. Die Bevölkerung jeder Stadt ist von Anfang an konstant.
- Lebenslanger Schutz mit Geburten (`d i = 0`), Gammaverteilungen und Bedingung (C) sind nicht enthalten.

## Warum die Aussage stimmen sollte (von Hand, vor dem Lean-Beweis geschrieben)

Abschnitte und Lemmas aus `../schutzverlauf-sirs-lean/BEWEIS.md`. Sei * das Gleichgewicht, ρ_i = S_i*, K = `nextGen` und a_ij = ρ_i K_ij J_j*. Dann ist Σ_j a_ij = J_i*.

1. Lemma B gilt in jeder Stadt für sich, mit ihrem ρ_i und jedem Zustrom F_i. Mit N_i = ρ_iF_i ist S_i/ρ_i = J_i/N_i, also U_i' = −h_i(J_i) + h_i(N_i) − D_i, h_i(x) = x − J_i* ln x.
2. Jensen mit den Gewichten a_ij/J_i* gibt J_i* ln(N_i/J_i*) ≥ Σ_j a_ij · (Mittel von ln(J_j/J_j*) über die Vergangenheit), bis auf abklingende Fehler.
3. Es gibt Gewichte v_i > 0 mit Σ_j v_i a_ij = Σ_j v_j a_ji (schon in Lean, `exists_balancing_weights`). Damit heben sich in Σ v_i U_i' die Terme in J und in ln J auf wie bei einer Stadt, und es bleibt −Σ v_i D_i.
4. Existenz und Eindeutigkeit des Gleichgewichts folgen aus dem vorhandenen Netzsatz mit γ_i = c_i+m_i, W_ij = K_ij(c_j+m_j) und Immunitätsrate (c_i+m_i)(d_i+m_i)/c_i, denn die Gleichungen für das Gleichgewicht sind dieselben.
5. **Mehr Arbeit** ist nur die Ausbreitung: Aus Infektion in einer Stadt muss F_i > 0 und eine höchstens linear wachsende Schranke für −ln F_i in jeder Stadt folgen. Eine Stadt allein muss sich dabei nicht selbst anstecken können, der Weg führt über Rundwege im Netz.

In keinem Schritt kommt vor, ob m_i null ist oder nicht. Deshalb kostet die Mischung nichts.

## Selbst nachgesehen

`Statement.lean` übersetzt ohne Fehler, `source_check.py` meldet nichts. Alle sechs Aussagen sind in Lean ausgeführt (`Main.lean`, `Controls.lean`), Einzelheiten zu den Prüfläufen in `BEWEIS.md`.

## Nicht enthalten

SEIRS, also Modelle, in denen die Genesung erst nach der Latenz beginnt (hier läuft sie ab der Ansteckung, auch wenn `lam` eine Latenz hat). Außerdem: R0 ≤ 1, nicht irreduzible Netze, Geschwindigkeit des Einpendelns, Stabilität als eigene Aussage, Umzüge, allmählicher Verlust des Schutzes, andere Verteilungen der Schutzdauer, Tod durch die Krankheit.

**Literatur:** Neuheit wird nicht behauptet. Die nächsten bekannten Sätze stehen in `../../literatur/2026-12-27_schutzverlauf-sirs-neuheit.md`, Abschnitt 4, die nur aus Abstracts bekannten Arbeiten dort in Abschnitt 8.
