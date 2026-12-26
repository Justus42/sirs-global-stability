# Jahreszeiten: Wann gibt es genau eine Jahreswelle?

26.12.2026, Claude Opus 5.6 (KI), Erkundung, eine Runde. Ein Handbeweis (Status **behauptet**, `BEWEIS.md`), der Rest ist Rechnung und damit nur ein Hinweis. Kein Lean, kein Mathematiker hat es geprüft.
Zeichen: [V] Volltext, [T] Teile, [A] nur Abstract oder Suchauszug, [E] eigene, ungeprüfte Überlegung, [N] eigene Rechnung.

## 1. Antwort

1. **Ja, die Bedingung von der Altersstruktur überträgt sich.** Hält die Immunität im Mittel höchstens **doppelt so lange wie die Infektion** und kann sich die Infektion halten, dann gibt es genau eine Jahreswelle, und jeder Start mit Infektion läuft dorthin. Das gilt für jede Form und Stärke der Jahreszeit und **im ganzen Städtenetz** (Satz 1). Im Netz ist die 2 die genaue Grenze (Satz 2).
2. **Für echte Atemwegsinfekte hilft das nicht.** Dort hält der Schutz viel länger.
3. **Rechnerisch reicht es viel weiter, und die Regel ist einfach [N].** Schwankt die Ansteckung wie eine Cosinuskurve, fand ich nur eine Jahreswelle, solange

   **Stärke der Jahreszeit × (Dauer der Immunität / Dauer der Infektion) unter etwa 2,9** liegt.

   Bei 5 Tagen Infektion und ±10 % sind das rund 145 Tage Immunität, bei ±5 % rund 290 Tage. R0 und Zahl der Städte braucht man dafür nicht zu kennen. Bewiesen ist das nicht.
4. **Chaos ist für das einfache Modell mit Geburten und lebenslanger Immunität (SIR) seit 2017 bewiesen**, laut Abstract. Dieses Chaos ist nach einer späteren Arbeit in Simulationen nicht sichtbar. Für Schutzverlust (SIRS) habe ich keinen Beweis gefunden.

**Lohnt es sich?**

| Frage | Urteil | Aufwand |
|---|---|---|
| Satz 1 nach Lean | **Ja, als kleiner Zusatz.** Der schwierige Kern (Lemma 1) steht für die Altersstruktur schon in Lean. Praktisch wenig wert, aber ein sauberer Satz für beliebige Jahreszeiten | mittel, Hauptarbeit: das Dauerhaftbleiben der Infektion. Das kann man auch als Voraussetzung nennen |
| **Die Regel aus Punkt 3 beweisen** | **Ja, das ist die lohnende offene Frage.** Eine Runde auf dem Papier, zuerst für den Grenzfall in Abschnitt 4 | groß, Ausgang offen. Mit einer schlechteren Zahl als 2,9 vielleicht erreichbar |
| Chaos bei SIRS beweisen | **Nein.** Laut Literatur im Wesentlichen erledigt, ein Übertrag wäre absehbar | groß |

![Schwelle](results/schwelle.png)

Rot: kleinstes Verhältnis, bei dem die Suche Raten mit instabiler Jahreswelle fand (Cosinus, eine Stadt, alle R0 und alle Zeitmaßstäbe).

## 2. Was bekannt ist

| Arbeit | Inhalt | Bedeutung |
|---|---|---|
| [Katriel 2013](https://arxiv.org/abs/1307.5050) [V] | Jahreswelle existiert genau bei R0 > 1, auch bei SIRS. Stabil laut Text bei genügend schwacher Jahreszeit, ohne Zahl. Chaos für das normale SIR nannte er 2013 offen | Existenz erledigt |
| [González-Ramírez u. a. 2015](https://ejde.math.txstate.edu/Volumes/2015/300/gonzalez.pdf) [V] | SIRS, eine Stadt: Theorem 2.9 gibt Eindeutigkeit und Anziehung, wenn η + μ > 2β_u M_I und γ + μ + η > 2β_u M_S, mit M_S und M_I als oberen Schranken für Empfängliche und Infizierte | Braucht Schranken an die Lösung und die größte Ansteckungsrate. Satz 1 braucht nur zwei Zeiten und gilt im Netz |
| [Augeraud-Véron, Sari 2014](https://doi.org/10.1007/s00285-013-0645-y) [A] | SIR mit Schulzeit und Ferien: genau eine Jahreswelle bei jeder Stärke, daneben mehrjährige | Eindeutig heißt nicht anziehend |
| [SIRS auf skalenfreiem Netz, 2022](https://doi.org/10.1142/S0218339022500243) [A] | Laut Auszug bei R0 > 1 immer genau eine anziehende Jahreswelle | Passt ohne Zusatzbedingung nicht zu unseren Rechnungen. Volltext nicht erreichbar, ich behaupte keinen Fehler |
| Glendinning, Perry 1997 (J. Math. Biol. 35), zitiert nach Katriel, nicht gelesen | Chaos bewiesen, aber bei anderer (nichtlinearer) Ansteckung | nicht das einfache Modell |
| [Wu, Chen, Yuan 2008](https://doi.org/10.1109/ICYCS.2008.477) [A] | SEIR (mit Latenzzeit), Cosinus: Chaos mit Rechnerhilfe streng nachgewiesen | erster Nachweis laut Abstract |
| [Barrientos, Rodríguez, Ruiz-Herrera 2017](https://doi.org/10.1007/s00285-017-1130-9) [A] | **SIR: Chaos ohne Rechner bewiesen,** bei seltenen Geburten und schneller Genesung und Ansteckung | beantwortet Katriels Frage |
| [Carvalho, Rodrigues 2022](https://arxiv.org/abs/2103.13160) [T] | Abgewandeltes Modell: sichtbares Chaos. Über die Arbeit von 2017: stufenförmige Jahreszeit, das Chaos dort habe Maß null und sei in Rechnungen unsichtbar. Ihre Methode gehe beim klassischen SIR nicht direkt | Sichtbares Chaos im einfachen Modell: keinen Beweis gefunden |
| [Carvalho 2025](https://doi.org/10.1038/s41598-025-28016-3) [V] | Sichtbares Chaos bei quadratischer Ansteckung | wieder ein anderes Modell |

- **Übertrag auf SIRS [E]:** Das Chaos von 2017 beruht vermutlich auf einer Dehnung über endliche Zeit, die kleine Änderungen des Modells übersteht. Für sehr langsamen Schutzverlust ist es deshalb auch bei SIRS zu erwarten. Den Volltext konnte ich nicht lesen.
- **Neuheit offen.** Eine Bedingung wie in Satz 1 oder die Regel aus Punkt 3 habe ich nicht gefunden. Gesucht: alphaXiv, PubMed, Websuche. Nicht gesucht: MathSciNet, zbMATH. Die Eigenperiode und die Resonanz dahinter sind lange bekannt (`../jahreszeiten/BERICHT.md`).
- Abstracts mit doi 10.1007 und 10.1038 stammen aus PubMed.

## 3. Rechnungen [N]

Gemessen wird immer q = Dauer der Immunität / Dauer der Infektion.

| Frage | Ergebnis | Datei |
|---|---|---|
| Satz 1, 200 Zufallsnetze, 1 bis 5 Städte, zufällige Jahreszeiten in Kontakten und Raten | In einem Netz stirbt die Infektion aus. In allen 199 anderen treffen sich die zwei Starts. Kontrolle bei q = 40: 16 von 40 Startpaaren treffen sich nicht | `theorem.txt` |
| Satz 2, 80 Städte, q = 6 | Eine Abweichung von 1 % der Infizierten (im Logarithmus 0,01) wächst in 15 Perioden auf 0,55 bis 0,63 und bleibt groß, wenn die Grundansteckung klein ist. Mit größerer Grundansteckung verschwindet sie. Dieselben Kontakte bei q = 2: verschwindet | `network.txt` |
| Eine Stadt, **beliebige Form** der Jahreszeit | Instabil ab q ≈ 8,3 gefunden, bei q = 8 nicht mehr. Ob dort die Grenze liegt, ist offen, eine andere Form könnte tiefer kommen | `shapes.txt` |
| Eine Stadt, Cosinus | Tabelle unten | `cosine.txt` |
| Andere Rhythmen neben einer stabilen Jahreswelle | Bei schwächerem q als in der Tabelle keine gefunden. Rhythmen über mehr als zwei Jahre erst ab etwa dem doppelten q | `walk.txt` |
| 2 und 3 Städte, Cosinus, gleiche oder verschobene Jahreszeiten | Bei Stärke × q ≤ 3 bleibt die Jahreswelle stabil (größter Faktor 0,91). Kontrolle bei 5,6: Suche findet Instabiles in 6 von 8 Läufen | `netcosine.txt` |

| Stärke der Jahreszeit | ±1 % | ±2 % | ±5 % | ±10 % | ±20 % | ±30 % | ±50 % | ±100 % |
|---|---|---|---|---|---|---|---|---|
| instabil möglich ab q ≈ | 306 | 156 | 66 | 36 | 22 | 17 | 14 | 13 |
| Stärke × q | 3,1 | 3,1 | 3,3 | 3,6 | 4,4 | 5,1 | 6,9 | 13 |

- **Unter q ≈ 12,8** fand ich mit Cosinus also bei keiner Stärke etwas anderes als eine stabile Jahreswelle.
- **Die Regel ist vorsichtig.** Der schlechteste Fall hat R0 knapp über 1 und eine Immunität von etwa einem halben Jahr. Andere Krankheiten vertragen mehr. Oberhalb der Regel ist deshalb nichts gesagt, die Jahreswelle kann trotzdem die einzige sein.
- **Zwei gleiche Ansteckungsgipfel im Jahr:** Hier kann es zwei Jahreswellen geben, eine mit großer Frühjahrs- und eine mit großer Herbstwelle. Das ist der Zweijahresrhythmus, nur auf ein halbes Jahr bezogen.
- **Verfahren:** Bei beliebiger Form gibt man den Verlauf der Ansteckung vor und rechnet die passende Jahreszeit aus. So ist jeder Verlauf erlaubt, und man muss keine Welle suchen. Der Rest ist gezielte Suche mit wechselnden Startwerten. Sie kann Fälle übersehen.

## 4. Die genaue offene Frage

Für schwache Jahreszeit und lange Immunität bleibt vom Modell eine einzige Gleichung übrig (Zeit in Immunitätsdauern, u = Logarithmus der Infizierten, K = Stärke × q):

```
u' = ρ + K cos(ωt) − x,    x' = e^u − x
```

**Frage:** Gibt es ein K0 > 0, sodass für alle K ≤ K0 und **alle** ρ, ω > 0 genau eine periodische Lösung existiert und alles anzieht?

- Rechnung: örtlich stabil bis K ≈ 2,96, instabil ab 2,97 bei ρ ≈ 4,4 (`limit.txt`).
- Für große ρ gibt eine Energiebilanz in führender Ordnung als Schwelle für den doppelten Rhythmus genau K = 3, für längere Rhythmen 6,9 und mehr (`melnikov.txt`) [E]. Das passt zum Faktor zwei in `walk.txt`.
- Schwierig ist „alle ρ“: Für jedes feste ρ ist ein kleines K0 absehbar. Für große ρ wird die Dämpfung im Vergleich zur Schwingung beliebig schwach, dort muss man über die Energie mitteln.
- Danach bleiben der Weg zurück zum vollen Modell und das Netz.

**Vorschlag für die nächste Runde:** nur dieser Grenzfall, auf dem Papier. Klappt er nicht mit irgendeinem K0, aufhören.

## 5. Grenzen

- Eine andere Sitzung muss `BEWEIS.md` noch gegenlesen, vor allem Lemma 2 und das zitierte Dauerhaftbleiben der Infektion.
- Es fehlen Zufall, Geburten, Altersgruppen und neue Varianten. Der Schutz geht rein zufällig verloren. Keine Aussage über echte Krankheiten.
- `run_all.sh` rechnet alles neu.
