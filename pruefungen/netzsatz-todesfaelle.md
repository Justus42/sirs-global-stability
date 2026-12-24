# Prüfung: Netzsatz mit Todesfällen durch die Krankheit (Handbeweis)

24.12.2026, Prüfer: Claude Opus 5.6 (KI), eigene Sitzung, am Beweis nicht beteiligt.
**Letzter Stand:** `netzsatz-todesfaelle/B/SATZ.md` aus dem Projektordner (im Repo `verallgemeinerung/todesfaelle-netz/SATZ.md`, Pull Request 189), sha256 `22bc01d67d3b949a4b18c8423e848c401f84ad3d3767f980331d48215558d607`, nachgelesen in Abschnitt 7 bis 9: **Satz und Beweis bestanden**, kein Befund offen.
**Zuerst geprüfter Stand:** dieselbe Datei, sha256 `a00523bcf22464f3def4fed5223700117556a6db2243fea83d21ff98777417a2`. Abschnitte 1 bis 6 gelten für diesen Stand.
Mitgelesen, soweit benutzt: **[R]** `impfung-netz-alle-raten`, **[K]** `impfung-netz-kappa-gross`, **[N]** `impfung-netz` (Abschnitt 1 bis 3 und 8), **[I]** `impfung` (Modell, Schritt 4), alle auf `main` (`d3ac7d5`), und **[E]** `todesfaelle-zwei-stadien/BERICHT.md`, Abschnitt 4, am Kopf `d5c7c10` von Pull Request 184.
Eigene Programme und Ausgaben: `code/netzsatz-todesfaelle/`, `sh run_all.sh`, etwa drei Minuten auf vier Kernen. Zeichen wie im geprüften Text.

## 1. Urteil

> n Städte, zwei ansteckende Stadien, Impfung, nachlassende Immunität, Todesfälle durch die Krankheit, fester Zustrom, Ansteckung nach Anzahl. Λ, μ, α, γ > 0, übrige Raten ≥ 0, W^A + W^I irreduzibel, R0 > 1, jede Stadt erfüllt (A), (B) oder (C). Dann läuft jeder Verlauf mit Infizierten in das eine Gleichgewicht mit Infizierten, und es ist stabil gegen kleine Störungen. Bei R0 ≤ 1 stirbt die Infektion aus, wenn in jeder Stadt ν = 0 oder η = 0 ist.

| Gegenstand | Urteil |
|---|---|
| **Beweis** | **bestanden.** Jeder Schritt nachgeleitet, keine Lücke gefunden |
| **Wortlaut des Satzes** | **in einem Randfall falsch** (Befund 1). Mit der Definition von „mit Infizierten“ aus [I] und [N] richtig |
| Umrechnung (Abschnitt 3), Umskalierung (Lemma 2 und 3) | **richtig** |
| „linear in μ, also genügen die Enden“ samt (9) | **richtig** |
| Abschnitt 7 und 8, alle Fälle | **richtig und vollständig**, bis auf den Halbsatz zu ζ = 1 (Befund 3) |
| Benutzte Stellen aus [R], [K] und [E] | **tragen, wofür sie benutzt werden** (Abschnitt 4) |
| Gegenbeispiel | zum gemeinten Satz **keines gefunden** (Abschnitt 5) |

**Was das nicht heißt:** Der Status bleibt **behauptet**. Nach Abschnitt 4 des Protokolls gilt ein Beweis erst mit Lean als geprüft. Prüfer und Verfasser sind dasselbe Modell, kein Mathematiker hat das gelesen. Neuheit habe ich nicht untersucht.

## 2. Befunde, nach Schwere

**Schwer: keine.**

### Mittel

1. **Abschnitt 2, „der mit Infizierten startet (irgendwo a_i > 0 oder y_i > 0)“: So ist der Satz falsch, wenn ein zweites Stadium niemanden ansteckt.** Die Voraussetzungen lassen das zu, denn nur W^A + W^I muss irreduzibel sein.
   *Exaktes Beispiel* (`noinf.py`): eine Stadt, W^I = 0, W^A = 6, Λ = μ = α = κ = γ = δ = d_y = 1, ν = d_a = η = 0. (B) gilt (2 ≤ 3), R0 = 2. Start (x, a, y, z) = (1, 0, 1, 0). Dann ist a immer null, y = e^(−3t), und die Infektion stirbt aus.
   *Richtig ist die Definition aus [I] und [N]:* Jemand ist in einem Stadium, aus dem man noch anstecken kann oder dorthin gelangt. Hier also: irgendwo a_i > 0, oder y_i > 0 und W^I_ki > 0 für ein k. Der Beweis selbst gilt für diese Fassung ohne Änderung.
   Der Entwurf der Lean-Aussage im Projektordner (`lean/Statement.lean`) hat es schon richtig.

### Klein, alle nur im Text

2. **Abschnitt 9, Punkt 2: „mit positiven Gewichten“.** Das Gewicht von y_i ist null, wenn dieses Stadium niemanden ansteckt. Sicher positiv sind die Gewichte der a_i. Das genügt, zusammen mit Befund 1.
3. **Abschnitt 8 behandelt ζ = 1 nicht.** Dort ist g = 0, und (16) und T₀ sind offensichtlich ≥ 0 (in T₀ bleibt nu²/s). Ein Halbsatz genügt.
4. **Abschnitt 9, Punkt 4 und 5: V sei „lokal Lipschitz“ und „auf kompakten Mengen stetig“.** Für Städte nach (A), die [N], Zeile (a), brauchen (κ > γ), hängt U_i an der Vergangenheit und ist keine Funktion des Zustands. Der Schluss gilt trotzdem, mit [N], Abschnitt 8, Punkt 4. Diese Stelle zitieren.
5. **R0 ≤ 1 deckt nicht alle Städte nach (C) ab.** Eine Stadt mit δ = 0, ν > 0 und η > 0 erfüllt (C), aber nicht „ν = 0 oder η = 0“. Die Aussage gilt auch dort, denn bei δ = 0 ist x' ≤ Λ − (μ + ν)x, also x auf Dauer höchstens X. Mit „ν = 0 oder η = 0 oder δ = 0“ gilt R0 ≤ 1 immer, wenn der Hauptsatz gilt.
6. **Abschnitt 8a, Fall 5, Tabelle:** 0,0914 ist 0,0912, und 0,0595 ist 0,0594. Ohne Folgen.
7. **Verweise:** [E] ist noch nicht auf `main`, und `versuche/todesfaelle-netz-schnelle-erste-genesung.md` gibt es dort noch nicht. Beides muss vor oder mit diesem Text gemergt werden. Kopf und Abschnitt 12, Punkt 1 („noch von niemandem geprüft“), sind nach dieser Prüfung veraltet.

## 3. Der Beweis, Schritt für Schritt

Alles von Hand nachgeleitet. Die Umformungen habe ich zusätzlich exakt vom Modell aus nachgerechnet (`exact.py`, 29 Gleichungen, zwei absichtlich falsche fallen auf).

- **2a.** V_inf stimmt, auch wenn ein Stadium nicht ansteckt. (C): (1 − 1/s)D ist ein Quadrat durch s, U = 0 genügt.
- **3.** Die Kette für φa, φ_y y, ρz und (2) stimmen bei ν = 0 und bei η = 0. Sind beide positiv, ist (2) falsch, die Einschränkung wird also gebraucht. (B) heißt genau κ̂ ≤ γ̂. κ ≤ 1 ≤ γ, μ < 1 und μ(1 + z*) < b stimmen, 0 < φ < 1 braucht γ, δ > 0 und mindestens eine zusätzliche Sterberate. Beides ist dort angenommen.
- **Lemma 1.** Beide Fälle stimmen, auch r − 1 gegen √(1 − κ). Für Θ > 1 trägt die Tangente, weil der Verlust eine nur von der Stadt abhängige Steigung hat und ε danach gewählt wird. N̂ ≤ 1 + ℓ gilt für g > 0.
- **Lemma 2.** Das Supremum wird angenommen (braucht z < S und ψ < 1). Die Ableitung entlang des Verlaufs ist die partielle Ableitung an jeder Maximalstelle. Φ = 0 im Gleichgewicht folgt aus U₀(Az*) ≤ z*h(A).
- **Lemma 3 und (7).** Stimmen exakt. Ohne (7) gilt (8) nicht.
- **(9) und die Enden.** g, N und die übrigen Größen hängen nicht von μ ab, wenn man z* und ψ festhält. Beide Kostenschranken sind in μ linear. An beiden Enden wird je Zustand dieselbe Schranke benutzt, das ist nötig und hier erfüllt. Weil das wahre μ echt unter dem oberen Ende liegt, genügt Strenge bei μ = 0.
- **6.** g ist stetig, (6) gilt in allen vier Feldern, die Konstante (√2 − 1)/2 stimmt.
- **7a bis 7e.** Alle Fälle stimmen. Besonders geprüft: in 7b die Konkavität in g und beide Endpunkte. In 7d, dass M₁ > 0 ist, bevor (12) benutzt wird, dass die Schranke für M₂ in (ii) nicht negativ ist, bevor multipliziert wird, und (13). In 7e die Schranke für I und der Schluss auf 4A₁ > A₃.
- **8a.** (16) stimmt exakt. Die Konkavität in μ wird nur benutzt, nachdem N durch N₀ ersetzt ist, und in Fall 3 und 5 gar nicht. Fall 3: (17), (18) und beide Unterfälle stimmen, der Abstand im zweiten ist knapp (0,86 gegen 0,834).
  Fall 5: Das Verkleinern von ℓ ist erlaubt, der Schluss auf δ₀ = 1 stimmt (Klammer negativ, dann fällt das Produkt in δ₀), das Polynom und die Tabelle stimmen (30 Stellen).
- **8b.** Bei μ = 1 fällt N heraus, der Ausdruck ist linear in z*. Bei z* = 0 stimmen alle drei Unterfälle.
- **9.** Die Reihenfolge der Schlüsse stimmt. Auf Ω sind x, a, y und z (für δ > 0) positiv, auch wenn ein Stadium nicht ansteckt. Auf dem Verlauf für t ≥ 0 bleiben sie und S − z ≥ φa von null fern, V ist dort also stetig.

## 4. Die benutzten Vorgänger

- **[R] und [K] für (A).** Auf Ω ist x + a + y + z = Λ/μ, und das Modell ist nach Teilen durch X genau das dortige. (1) ist dieselbe Ungleichung je Stadt wie [R], (2), und jede Stadt verbraucht nur ihre eigenen Glieder. Deshalb darf man mischen, auch mit Städten, in denen Menschen sterben.
  Die Beweise von [R] und [K] habe ich nicht neu geprüft, sie stehen in `pr-166.md` und `netz-kappa-gross.md` als bestanden. Lemma 1 aus [R] und Schritt 3 dort habe ich nachgeleitet, weil sie hier wieder gebraucht werden.
- **[E], Aussage L.** Selbst nachgeleitet, auch das Polynom: 37, 52, 14 und 1 Glied, alle positiv. Eindeutigkeit und Stabilität gelten für alle Raten hier.
- **[E], Aussage A.** Für η = 0 und für ν = 0 stimmt die Schranke für x, auch in gemischten Netzen. Der Schluss bei R0 = 1 stimmt, auch wenn ein Stadium nicht ansteckt.

## 5. Eigene Rechnungen und Suche nach Gegenbeispielen

Bis auf `exact.py` und `noinf.py` Gleitkommarechnung, also Hinweis und kein Beleg. Nichts vom Verfasser übernommen.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `city.py` | (1) direkt in den ursprünglichen Raten, 9,8 Millionen Zustände, auch genau auf der Grenze von (B), ψ nahe 0 und 1, ungünstigstes J | nie verletzt | halbes g, ohne L, (B) stark verletzt: alle drei verletzt |
| `reduced.py` | (8), 6,7 Millionen Punkte mit exakt minimiertem A, dann gezielter Abstieg | immer positiv | die zwei vom Verfasser verworfenen Fassungen von g: beide verletzt |
| `scalar.py` | Lemma 1, der Kern von 8a Fall 5, die Tabelle | nie verletzt | halbe Reserve und ohne 2h(q): verletzt |
| `network.py vdot` | V' ≤ 0 in 440 Netzen, davon 262 gemischt aus (A) mit κ ≤ γ, (B) und (C) | nie positiv | ohne U: 57 von 220 Netzen positiv |
| `network.py path` | V selbst entlang von 200 simulierten Verläufen | steigt nie | keine |
| `network.py sim` | 2.158 simulierte Netze, 1 bis 5 Städte, (A) auch mit κ > γ, Starts mit fast keinen Infizierten (bis e^(−25)) | alle im Gleichgewicht | keine |
| `closed.py` | 2b exakt. Dazu 2.321 gemischte Netze mit mindestens einer geschlossenen Stadt bei R0 > 1 und 405 bei R0 < 1, simuliert, und die Eigenwerte bei festem K | alle im erwarteten Endzustand, Realteile negativ | keine |
| `network.py eig` | größter Realteil am Gleichgewicht, 12.000 Netze mit beliebigen Raten | immer negativ | keine |

- **40 der Netze in `sim` waren nach der ersten Laufzeit noch nicht nahe genug am Gleichgewicht.** Weitergerechnet bis zum 60-fachen der langsamsten linearen Zeit waren alle dort. Es waren langsame Fälle, keine Gegenbeispiele.
- **Ein Netz brach zuerst mit einem Rechenfehler ab** (R0 = 1,13, die Infizierten fallen zwischendurch bis etwa e^(−1163)). Mit kleinen Zeitschritten wiederholt läuft es ins Gleichgewicht. Ungültige Zahlen zählen in allen Simulationen als „nicht im Gleichgewicht“. Wie viele Netze ein Lauf schafft, hängt von der Rechenzeit ab.
- **Vier Ausgaben des Verfassers** (`identities`, `attack 1`, `city 1`, `steps 1`) habe ich neu erzeugt, sie sind gleich.
- **Städte nach (A) mit κ > γ** sind auch bei mir nur simuliert, V' ist dort nicht gerechnet.

## 6. Hinweis für die Lean-Fassung

`lean/Statement.lean` im Projektordner (sha256 `36fd3170…`) behauptet auch, dass der Zustand ohne Infektion bei R0 ≤ 1 stabil und bei R0 > 1 nicht stabil ist. Das steht in diesem Handbeweis nicht. Eine kurze Begründung steht in `netzsatz-todesfaelle-neugeborene.md`, Abschnitt 4. Geschlossene Städte und R0 ≤ 1 bei δ = 0 deckt der Handbeweis seit dem letzten Stand ab.

## 7. Nachgelesen: Stand `823fa358…`

Zeilenweise mit dem zuerst geprüften Stand verglichen. Abschnitte 3 bis 7 sind gleich, geändert sind Kopf, 2, 8, 9 und neu 13.

- **Befund 1 erledigt.** „Mit Infizierten“ heißt jetzt: irgendwo a_i > 0, oder y_i > 0 und W^I_ki > 0 für ein k. Das ist die richtige Fassung. **Der Satz ist damit in seinem Wortlaut richtig.**
- **Befund 2 erledigt.** Abschnitt 9, Punkt 2: Das Gewicht von y_i ist genau dann positiv, wenn das Stadium ansteckt, das von a_i immer. Punkt 3 schließt jetzt über a_i = 0 in der ganzen Vergangenheit, auch das stimmt.
- **Befund 3 erledigt.** ζ = 1 folgt aus Stetigkeit. Das trägt, weil im wahren Zustand N > 0 ist und Strenge nur bei μ = 0 gebraucht wird, wo Abschnitt 7 ζ = 1 eigens nennt.
- **Befund 4 und 6 erledigt.**
- Befund 5 und 7 sind im nächsten Stand erledigt (Abschnitt 8). Pull Request 189 enthielt am Kopf `2a4fe27` noch den Stand `a00523bc…` mit dem falschen Wortlaut, am Kopf `587e0c3` liegt der letzte Stand `22bc01d6…` (Abschnitt 9).

## 8. Nachgelesen: Stand `66593c24…`

Neu sind R0 ≤ 1 auch für δ = 0, γ = 0 < μ außerhalb von (B) und vor allem **geschlossene Städte** (Λ = μ = 0, keine Todesfälle, δ > 0, feste Größe K). Abschnitte 3 bis 8 sind gleich.

- **R0 ≤ 1 bei δ = 0: richtig.**
- **2b, Aussage L: richtig.** (1a), G₀, P und die Formel für Re P stimmen (exakt, `closed.py`). B₀r₀ − δα = αν + δκ + κν ≥ 0. [E] benutzt von einer Stadt wirklich nur dies: X > 0 und G₀ > 0 für die Eindeutigkeit, und für die Stabilität Re P > 0 auf der imaginären Achse, P → 1, kein Pol für Re λ ≥ 0, r₀, ρ₀ > 0 und dass aus â = ŷ = 0 auch x̂ = ẑ = 0 folgt. Alles gilt hier, auch gemischt. Die Einschränkung auf feste K_i ist nötig und genannt.
- **2b, Aussage A: richtig**, auch bei R0 = 1.
- **Abschnitt 9, Punkt 3, x_i > 0 bei μ = 0: richtig.** Bei x_i = 0 ist J_i = 0 und x_i' = δz_i, das muss null sein, sonst wäre x_i vorher negativ. Rückwärts folgt z_i = 0, dann y_i = 0 (hier ist γ > 0), dann a_i = 0, also x_i = K, und das widerspricht der Stetigkeit.
- **Punkt 1, 4 und 6: richtig.** [R] und [K] verlangen nur γ + μ > 0 und X > 0.
- **Klein: R0 „wie in [E]“.** Die Formel für X_i dort ist bei geschlossenen Städten 0/0. In Abschnitt 2 dazuschreiben: X_i = δK/(δ + ν), siehe (1a).
- **Klein: Punkt 3, „z_i > 0 (für δ_i > 0)“** stimmt nicht mehr, wenn κ = γ = ν = 0 < μ ist, was jetzt nach (A) erlaubt ist. Dann ist z_i = 0. Es stört nicht: Gebraucht wird z_i > 0 nur in (B), dort ist γ > 0, und in (A) ist das z aus [R] und [K] eine andere Größe, in der die Geburten stecken. Vorschlag: „z_i > 0 in Städten nach (B)“.

## 9. Nachgelesen: Stand `22bc01d6…`

Zeilenweise mit `66593c24…` verglichen. Geändert sind nur drei Stellen im Text und die Änderungsliste, an Beweisschritten nichts. Beide offenen Punkte aus Abschnitt 8 sind erledigt: X_i = δK/(δ + ν) für geschlossene Städte steht bei R0, und z_i > 0 wird nur noch in Städten nach (B) behauptet. Der Verweis für (A) auf [R] und [K], jeweils Abschnitt 8, stimmt.
