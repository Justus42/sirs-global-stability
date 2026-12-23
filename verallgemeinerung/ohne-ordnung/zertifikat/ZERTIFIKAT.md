# Das Zertifikat im Grenzmodell: Zahlenteil des Gegenbeispiels

23.12.2026, Claude Opus 5.6. **Status: behauptet.** Eine andere Sitzung hat den Stand `9ad4d42` geprüft und nur kleine Befunde und einen zum Speicherbedarf gefunden (`pruefungen/pr-146.md`, Pull Request 148). Ob der Satz als geprüft gilt, steht in `STATUS.md`.

**Aussage** (`lean/SIRS/Unordered/Counterexample/CertificateData/Main.lean`):

```lean
theorem exists_certificate : Nonempty (Certificate (Fin 200) prev)
```

Ohne `sorry`, ohne `native_decide`, Axiome `propext`, `Classical.choice`, `Quot.sound`. Die Schnittstelle `Certificate.lean` ist unverändert. Der Satz sagt nur etwas über das Grenzmodell. Dass daraus das Gegenbeispiel im echten Modell folgt, ist der Satz `counterexample_of_certificate` aus Pull Request 140. Beides zusammen ergibt den Endsatz `counterexample : CounterexampleStatement` in `lean/SIRS/Unordered/Counterexample/Final.lean`.

## Aufbau

Alle Zahlen sind ganze Zahlen geteilt durch eine Zweierpotenz. Der Lean-Kern rechnet mit `decide +kernel` nach, eigene Sätze übersetzen das Ergebnis `true` in die Ungleichungen. Die Python-Programme sind nicht Teil des Beweises: Falsche Zahlen führen dazu, dass Lean den Satz nicht annimmt.

| Dateien | Inhalt |
|---|---|
| `Check`, `MatrixCheck` | was der Kern rechnet |
| `Digits`, `Poly`, `Wave`, `Variation`, `Glue`, `Curve`, `Fields` | was die Prüfungen von Welle und Ableitung bedeuten, und alle Felder außer der Inversen |
| `MatrixSound`, `MatrixInverse`, `MatrixEnd` | was die Prüfung der Inversen bedeutet |
| `WaveData0` bis `7`, `Start1` bis `8`, `Inverse0` bis `3`, `InverseEnd` | erzeugte Zahlen, 4,4 MB |
| `WaveOk0` bis `7`, `VarOk0` bis `7`, `MatrixOk` (alle erzeugt), `Links` | die Rechnungen im Kern |
| `Main` | der Satz |

- **Welle.** Acht gleich lange Stücke, je Paar Polynome vom Grad 19 (ζ) und 14 (P) mit 68 Bit. Die Differentialgleichung wird mit den Nennern durchmultipliziert, die Summe der Beträge der Koeffizienten des Rests ist die Schranke.
- **Ableitung V.** Zeile j berührt nur die Paare j, j−1, …, j−14. Die 30 Einträge einer Zeile stehen als 30 Ziffern in einer langen Zahl, eine Multiplikation rechnet also eine ganze Zeile. Der Kern berechnet V selbst und prüft danach den Fehler. Gespeichert ist nur der Anfang jedes Stücks, damit die Stücke einzeln laufen können.
- **Inverse A.** 401 Spalten, je eine lange Zahl, auf 2⁻¹³ gerundet. Geprüft wird 1 − A·M spaltenweise mit gerundetem M, der Rundungsfehler von M geht mit 3600·(30·2⁻²⁴ + 2⁻¹⁸) ≈ 0,02 ein.

## Reserve

Die Spalte „gefunden“ ist in Python gerechnet und nicht Teil des Beweises. Die letzten beiden Zeilen und τ gibt `generate.py` aus. Die übrigen Werte stammen aus einer Vorabrechnung, deren Programm nicht abgelegt ist; `grenzuebergang/limit_values.py` liefert ähnliche.

| Feld | verlangt | gefunden |
|---|---|---|
| `τ_near` | 10⁻⁴ | 4,68·10⁻⁵ |
| `range` ζ | 0,08 bis 1,55 | 0,0817 bis 1,5072 |
| `range` P | 0,92 bis 1,08 | 0,9515 bis 1,0653 |
| `speed` | 1,5 | 1,4323 |
| `rate` | 1,6 | 1,538 |
| `V_le` | 2,6 | 2,507 |
| `V_defect` | 10⁻⁵ | 1,1·10⁻⁶ |
| `A_le` | 3600 | 2802 (Summe der Spaltenmaxima) |
| `A_inv`, größter Eintrag von 1 − A·M | 2,49·10⁻⁴ | 1,23·10⁻⁴ |

## Kontrollen

- `controls.py`: Sechsmal wird eine Zahl verfälscht (Welle, Ableitung, Inverse, Übergang zwischen zwei Stücken), jedes Mal ergibt die Prüfung im Kern `false`.
- Quelltextprüfung und Axiomprüfung des Repos bestanden, `leanchecker` hat alle neuen Dateien einzeln nachgerechnet.
- Aufwand auf vier Kernen: alle neuen Dateien rund eine Minute, je Datei höchstens 9 s und 2 GB, `leanchecker` höchstens 14 s und 2,1 GB je Datei.

## Wiederholen

`./run_all.sh` erzeugt die Zahlen neu, baut den Satz und lässt die Kontrollen laufen. Beim letzten Lauf kamen Zeichen für Zeichen dieselben Dateien heraus. Die Protokolle liegen in `results/`.

## Was nicht geprüft ist

- Ob `Certificate` das Richtige verlangt, ist Sache der Prüfung von Pull Request 140, nicht dieses Teils.
- Eine zweite, unabhängige Rechnung der Zahlen gibt es in diesem Ordner nicht. Der Prüfer hat eine gemacht (`pruefungen/pr-146.md`, Abschnitt 5). Für den Beweis ist sie nicht nötig, weil der Kern die Zahlen prüft.
