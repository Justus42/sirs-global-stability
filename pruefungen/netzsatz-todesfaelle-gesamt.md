# Prüfbericht: Der ganze Netzsatz mit Todesfällen, Impfung und geimpften Neugeborenen

Geprüft: `netzsatz-todesfaelle/gesamt/SATZ.md`, sha256 `66bb6686…` (24.12.2026), verglichen mit
`netzsatz-todesfaelle/lean/Statement-v2.lean`, sha256 `003f344c…`.
Neue Fassungen `45cffcdd…` und `21a7d202…` (Pull Request 199, Kopf 73ae3b3) nachgelesen, siehe Abschnitt 8.
Prüfer: Claude Opus 5.6, eigene Sitzung, am Text nicht beteiligt. Alle Schritte selbst hergeleitet, eigene Programme.

## 1. Urteil

**Der Beweis hält. Keine Lücke, kein Gegenbeispiel.** Ein Satz der Kurzfassung (Abschnitt 1) beschreibt einen
offenen Fall falsch und sollte geändert werden (Befund 1). Satz und Lean-Aussage sagen dasselbe.
Der Status bleibt „behauptet“, bis ein Lean-Beweis vorliegt (Protokoll, Abschnitt 4).

## 2. Befunde

**Schwer:** keine.

**Mittel**

1. *Abschnitt 1, zweiter offener Fall.* Dort steht, man komme aus dem ersten Stadium „durch Genesung oder Tod
   deutlich schneller heraus als aus dem zweiten“. Das folgt nicht aus der Verletzung von (I₁) und (I₂).
   Gegenbeispiel zum Wortlaut (`example.py`): α = 10, κ = 2, γ = 1, δ = 8, d_a = 0, d_y = 3/2, ν = 1, η = 0.
   (I₁) hieße 24 ≤ 15, (I₂) hieße 16 ≤ 15, beide verletzt, der Fall ist also offen. Durch Genesung oder Tod
   verlässt man das erste Stadium aber mit Rate 2, das zweite mit 5/2, also langsamer.
   Richtig ist: Ist (I₁) verletzt, so gilt α + κ + d_a > γ + d_y, das erste Stadium ist *insgesamt*, mit dem
   Übergang ins zweite, kürzer als das zweite. Vorschlag: „das erste Stadium ist insgesamt deutlich kürzer als das
   zweite“, die genaue Angabe „beide Ungleichungen verletzt“ stehen lassen. Der Satz selbst ist nicht betroffen.

**Leicht**

2. *4b (iv)* benutzt X ≤ X° auf der Grenzmenge. Das braucht die Zusatzbedingung von Satz 2 (in jeder Stadt
   ν = 0, η = 0 oder δ = 0). Unter (A), (B°), (C) ist sie erfüllt, sie sollte an der Stelle genannt werden.
3. *Fassungen in der Kopftabelle.* [D] ist als 398767f7… angegeben, aktuell ist a811c664… (Pull Request 195).
   [P] ist als c645cfdd… angegeben, die Datei hat inzwischen den Stand fabea87d….
4. *„stabil“, „nicht stabil“, „läuft dorthin“* sind nicht erklärt. In Lean ist es Stabilität nach Ljapunow unter
   zulässigen Startwerten. Ein Satz genügt.
5. *Veraltete Nummern* in Kommentaren und Ausgaben von `identities.py` („5.1 G0“, „5.4 determinant“, „5.2, 5.3“) und im Kopf
   von `network.py` („section 5.3“, „section 5.2“). Außerdem nennt der Kopf des Textes „Abschnitt 4 und 5“ als
   ungelesen, Abschnitt 8 dagegen „4c und 5“. Teil 1 von `network.py` hat keine Kontrolle; der Text sagt das selbst.

## 3. Was hergeleitet wurde

| Stelle | Ergebnis |
|---|---|
| 4a Umrechnung | Stimmt genau, auch für gekoppelte Städte. σ > 0, R0 gleich (ähnliche Matrizen), Gleichgewichte entsprechen sich, (V) bleibt erhalten. |
| 4b (i) bis (v) | Stimmt, mit Befund 2. X ≤ X° einzeln nachgewiesen für ν = 0, η = 0, δ = 0 und für geschlossene Städte. Schluss für R0 = 1 trägt. |
| 4c Schritte 1 bis 4 | Stimmt. Die Liste dessen, was [D] benutzt, ist vollständig; keine Stelle braucht Z ≥ 0. Geschlossene Städte sind abgedeckt. |
| 5.1 bis 5.5 | Stimmt, einschließlich geschlossener Städte, G₀ > 0, Formeln (3) und (5) und des Störungsschlusses. |
| (B°) gleich „(B) oder (D)“ für γ > 0 | Stimmt, zusätzlich bei jeder Zufallsstadt nachgerechnet. |

**Die Fassung a811c664… von D/SATZ.md** habe ich Zeile für Zeile mit der von mir geprüften Fassung verglichen. Geändert ist nur
der Wortlaut. Der neue Nebensatz zu z > 0 stimmt: (D) erzwingt κ > 0, und mit a > 0 hat z stets positiven Zufluss.
Mein Urteil „Beweis hält“ gilt auch für sie.

## 4. Kurzfassung: Voraussetzungen und offene Fälle

Die Voraussetzungen sind genannt. Die offenen Fälle sind vollständig: Verneint man „(A) oder (B°) oder (C)“, bleiben,
jeweils mit Todesfällen und δ > 0, genau γ = 0, dann ν > 0 und η > 0, und schließlich ν > 0, η = 0 mit (I₁) und (I₂)
beide verletzt. Das ist die Liste in Abschnitt 1 und 7. Nur die Umschreibung des letzten Falls ist falsch (Befund 1).

## 5. Vergleich mit Lean

`Valid` ist (V), `CondA`, `CondB`, `CondC` sind (A), (B°), (C). Feld, zulässige Zustände, Zustand ohne Infektion und R0
stimmen überein. `FatalTheorem` ist Satz 1, `UnconditionalTheorem` ist Satz 2, `ThresholdLaw` enthält dieselben Teilaussagen.
Weder Text noch Lean behaupten in Satz 2 Stabilität des Gleichgewichts mit Infizierten. Verglichen ist nur die Aussage, kein
Lean-Beweis, und ich habe Lean nicht laufen lassen.

## 6. Eigene Rechnungen (Hinweise, kein Beweis)

| Rechnung | Ergebnis | Kontrolle |
|---|---|---|
| Formeln exakt (`exact.py`) | alle stimmen | falsche Rate wird erkannt |
| 510 Netze mit gemischten Bedingungen, je 3 Starts, zwei davon mit z = 0 unter z_m | alle enden im vorhergesagten Zustand; 267 davon mit (D)-Stadt und p > 0 | absichtlich falsches Ziel wird von keinem Start erreicht |
| 115 Netze außerhalb (A), (B°), (C), R0 < 1 | alle erlöschen | wie oben |
| 120 Netze mit offenen Fällen, R0 > 1 | alle laufen ins Gleichgewicht, kein Gegenbeispiel; schwacher Hinweis | wie oben |
| 1526 Netze mit beliebigen Raten | R0 > 1 (892): von 4 Startwerten stets dasselbe Gleichgewicht mit Infizierten, örtlich anziehend. R0 < 1 (634): keines gefunden | keine eigene |
| Kleine Störungen, 60 Netze | R0 = 0,5 und R0 = 1: Abweichung bleibt im Verhältnis zur Störung beschränkt | R0 = 3 wächst um Faktor 100 |

Im ersten Lauf der Verlaufsrechnung erschienen 4 Netze als Abweichung. Ursache war eine zu kurze Rechenzeit in meinem Programm
bei sehr langsamem ersten Stadium. Nach der Korrektur wurden diese Läufe ganz wiederholt, ohne Abweichung. Die Läufe
mit offenen Fällen, mit R0 < 1 außerhalb der Bedingungen und die Gleichgewichte stammen von vor der Korrektur; dort gab es keine Abweichung.
Bei den 115 Netzen waren 170 geplant, das Zeitlimit beendete den Lauf vorher.

Die Programme des Verfassers liefen bei mir mit genau denselben Ausgaben. Die Zahlen in Abschnitt 6 des Textes stimmen damit überein.

## 7. Grenzen

- Prüfer und Verfasser sind dasselbe KI-Modell und können denselben Fehler übersehen.
- Die Beweise zu (A), (B), (C) ([T]) habe ich gelesen, aber nicht vollständig nachgeprüft; dafür gibt es den dort genannten Bericht. Von [P] habe ich
  nur geprüft, was dieser Text daraus verwendet.
- Rechnungen decken nur zufällig gewählte Netze ab.

## 8. Nachtrag, 24.12.2026: neue Fassung nach den Befunden

**Fassung `45cffcdd…` des Gesamttexts: in Ordnung, das Urteil aus Abschnitt 1 gilt auch für sie.** Verglichen mit `66bb6686…`, jede geänderte
Stelle gelesen. Satz und Beweisschritte sind unverändert.

- Befund 1 behoben. Die neue Umschreibung stimmt: Sind (I₁) und (I₂) verletzt, so ist κ > 0 und damit α + κ + d_a > γ + d_y und
  δ > γ + d_y. Mit η = 0 sind also das erste Stadium und die Immunität im Mittel kürzer als das zweite Stadium.
- Befund 2 behoben. Der Verweis auf 5.3 (i) mit ζ = 0 trägt, auch für „bei X = X° ist X' ≤ −J“, in allen drei Fällen und in
  geschlossenen Städten.
- Befund 3 behoben. Die Prüfsummen von [T], [D] und [P] stimmen mit den Pull Requests 189, 195 und 190 überein.
- Befund 4 behoben. Die Erklärungen passen zur Lean-Aussage.
- Befund 5 behoben. Beide Programme liefen bei mir mit denselben Ausgaben; gegenüber vorher sind nur Beschriftungen anders.
- Was der Text im Kopf und in Abschnitt 8 über diese Prüfung sagt, stimmt.

**Begleitende Änderungen, verglichen mit Pull Request 189 (587e0c3): in Ordnung.** In `todesfaelle-netz/SATZ.md` (`6e9deb25…`) sind nur Verweise
und Angaben zum Stand geändert, kein Beweisschritt. Die Angabe in Abschnitt 11, was nach (D) offen bleibt, stimmt. In der Datei unter `versuche/`
(`96dd006d…`) ist eine Tabellenzeile geändert. Zwei Kleinigkeiten, beide freiwillig: In Abschnitt 11 ist γ = 0 nur für δ > 0 offen, denn δ = 0
deckt (C) ab. Und die Zeile unter `versuche/` verweist für den Rest auf Abschnitt 9 von (D), dort fehlt aber der Fall γ = 0; vollständig ist die
Liste in Abschnitt 7 des Gesamttexts.

**Fassung `21a7d202…` in Pull Request 199 (Kopf 73ae3b3): ebenfalls in Ordnung.** Neu sind nur Angaben zum Stand, vor allem der Verweis auf den
Lean-Beweis in Pull Request 196. `Statement.lean` dort (`79b24969…`, Kopf 31640e8) unterscheidet sich von `Statement-v2.lean` nur in zwei Kommentaren, wie der
Text sagt; mein Vergleich in Abschnitt 5 gilt also auch dafür. Den Lean-Beweis selbst habe ich nicht geprüft, das ist Pull Request 198. Programme und
Ausgaben sind gleich geblieben. Die beiden Kleinigkeiten in den begleitenden Dateien (`aa2e463a…`, `50ede41e…`) sind berichtigt.

Programme: `pruefungen/code/netzsatz-todesfaelle-gesamt/`, Start mit `sh run_all.sh`, Ausgaben dort in `results/`.
