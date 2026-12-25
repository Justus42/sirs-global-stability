# Neuheit der zwei Kernergebnisse

Stand 22.12.2026, Claude Opus 5.6. Kein Prüfurteil. „Nicht gefunden“ heißt nicht „neu“.

**Gegenstand:** der gemeinsame Hauptsatz (`verallgemeinerung/HAUPTSATZ_LEAN.md`) und die Grenze zwischen zwei und drei Immunstufen (`verallgemeinerung/IMMUNSTUFEN_LEAN.md`).

**Nachtrag vom selben Tag:** Liu, Li, Sun 2017 und Fan 2014 sind jetzt im Volltext gelesen (von Justus geliefert), siehe Abschnitt 3.5. An den Urteilen in Abschnitt 1 ändert sich nichts.

**Nachtrag 25.12.2026:** „Netz: nichts gefunden“ zu zwei Immunstufen war zu weit. Es gilt nur noch für allgemeine Netze. Für Netze nach Zahl der Kontakte gibt es SIQRS-Arbeiten (Li u. a. 2014, Huang u. a. 2017, Wei u. a. 2018, Fu und Wang 2022), siehe `2026-12-25_immunitaetssaetze-neuheit.md`.

Leseart: **[V]** Volltext, **[T]** Volltext in Teilen, **[A]** nur Abstract oder Suchauszug, **[Z]** nur über andere Arbeiten, **[E]** eigene Folgerung, ungeprüft.

## 1. Antwort

| Ergebnis | eine Stadt | Netz mit beliebig vielen Städten |
|---|---|---|
| **Hauptsatz** (Geburten, drei Sterberaten, Impfung, Sättigung) | **teilweise bekannt**, die Verbindung aller Zutaten wahrscheinlich auch (Lahrouz u. a. 2012, nur [A]) | **teilweise bekannt**: einzelne Zutaten und Sätze unter Zusatzbedingung. Der volle Satz ohne Zusatzbedingung: **nichts gefunden**. Vorbehalt: Luo u. a. 2021, ungelesen |
| **Zwei Immunstufen:** alles pendelt sich ein | **bekannt**, sogar mit Geburten und Todesfällen | allgemeines Netz: **nichts gefunden**. Netz nach Zahl der Kontakte: Vorarbeiten, siehe Nachtrag vom 25.12. |
| **Drei Immunstufen:** Gegenbeispiel | **bekannt seit 1981** | Schon eine Stadt genügt, der Satz ist also auch für Netze keine Neuheit |

**Folge für einen Text nach außen:** „Zwei Stufen ja, drei Stufen nein“ darf **nicht** als neue Entdeckung stehen. Möglicherweise neu ist nur die positive Hälfte auf dem Netz: Zwei Stufen reichen auch dann, wenn beliebig viele Städte mit
verschiedenen Raten verbunden sind. Dazu kommen die ausdrückliche Funktion V und der Beweis in Lean, zu beiden habe ich nichts gefunden.

## 2. Die Grenze bei den Immunstufen

### 2.1 Eine Stadt: bekannt

| Arbeit | Was sie zeigt | Leseart |
|---|---|---|
| Hethcote, Stech, van den Driessche 1981, SIAM J. Appl. Math. 40, 1–9, doi 10.1137/0140001 | Kette aus n immunen Stufen ohne Geburten, unser Modell mit einer Stadt. Ab n = 3 können Schwingungen entstehen (Hopf-Verzweigung). Für n = 1, 2 ist das Gleichgewicht lokal stabil | [Z], übereinstimmend bei Thieme und van den Driessche, bei Saad-Roy u. a. 2025 und in arXiv 2405.14576. Van den Driessche ist an zweien dieser Arbeiten selbst beteiligt |
| Stech, Williams 1981, J. Math. Biol. 11, 95–103, doi 10.1007/BF00275827 | Bedingung an die Verteilung der Immunitätsdauer, unter der das Gleichgewicht **global** stabil ist (Theorem 2.1). Wird sie echt verletzt, gibt es eine Ansteckungsrate mit instabilem Gleichgewicht (Theorem 3.1) | [Z], Wortlaut bei Thieme und van den Driessche |
| Thieme, van den Driessche, „Global stability in cyclic epidemic models with disease fatalities“, Fields Inst. Commun. 21 (1999), 459–472, doi 10.1090/fic/021/38, [Autorenfassung](https://math.la.asu.edu/~thieme/rev17f.pdf) | Die Einleitung nennt die globale Stabilität für n = 1, 2 ausdrücklich als bekannt, mit Verweis auf Hethcote 1976 und Stech, Williams 1981. **Theorem 6.1** beweist sie für zwei Stufen mit Geburten, Tod in jeder Stufe und wahlweise einem Übergang in dauerhafte Immunität, ohne weitere Bedingung an die Raten. Vorausgesetzt sind Geburten (μ > 0) | **[V]** (ausgelesener Text der Autorenfassung, siehe unten) |
| Saad-Roy, Boots, van den Driessche 2025, PLoS Complex Syst. 2(12), e0000075, doi 10.1371/journal.pcsy.0000075 | n Stufen mit Geburten und Tod. Für n = 2 nur **lokale** Stabilität, für n ≥ 3 Rechnungen mit Schwingungen | [T] |

**Leseweg bei Thieme, van den Driessche.** Gelesen ist der vollständige ausgelesene Text der Autorenfassung (15 Seiten), abgerufen über das Werkzeug alphaXiv, nicht das PDF selbst und nicht die Druckfassung. Der Text hat Zeichenfehler,
zum Beispiel erscheint das ε der zusätzlichen Sterberate als ≤. Seiten der Autorenfassung: Aussage über n = 1, 2 in der Einleitung S. 3, Voraussetzungen S. 7, Kriterium (Proposition 3.1) und Verweis auf Theorem 3.1 von Stech, Williams S. 9,
Corollary 4.1 S. 11, Theorem 5.1 S. 13 (Modell S. 12), Theorem 6.1 S. 15 (Modell S. 14).
**Nur eine Sitzung hat diesen Text gelesen.** Eine zweite konnte die Angaben nicht am Original vergleichen, weil der Host dort gesperrt ist.

**Unser Fall ohne Geburten** folgt nicht aus Theorem 6.1, denn es verlangt μ > 0. Er stützt sich auf die Aussage in der Einleitung (S. 3) und auf das Kriterium, das dort Stech, Williams 1981 zugeschrieben wird.

**Das Kriterium deckt unseren Fall ganz ab [E].** Q(a) sei die Wahrscheinlichkeit, nach der Zeit a noch immun zu sein. Die Bedingung lautet 1 + γ · Re ∫ Q(a) e^(−iωa) da > 0 für alle ω > 0.

- **Zwei Stufen, beliebige Raten δ₁, δ₂:** Der Realteil ist δ₁δ₂(δ₁ + δ₂) / ((δ₁² + ω²)(δ₂² + ω²)), also immer positiv. Die Bedingung gilt ohne Einschränkung an γ, δ₁, δ₂.
- **Drei gleiche Stufen mit Rate δ:** Der kleinste Wert ist −1/(108 δ). Verletzt ist die Bedingung genau dann, wenn γ > 108 δ. Unser Beispiel hat γ = 133, δ = 1 und liegt in diesem Bereich.

Beides habe ich numerisch nachgerechnet, ebenso das Beispiel β = 152, γ = 133, δ = 1: Die Linearisierung hat ein Paar von Eigenwerten mit positivem Realteil (0,00206 ± 2,567 i).
Damit ist auch **Satz 3 in `immunstufen/SATZ.md`** im Kern bekannt: Teil 1 ist Theorem 2.1, Teil 2 im Wesentlichen Theorem 3.1. Den Zahlenwert Θ_3 = 324 habe ich in keiner Quelle gesehen, er folgt aber direkt aus dem Kriterium.

Unser Gegenbeispiel mit ganzen Zahlen und sein Beweis in Lean sind eine Bestätigung eines bekannten Phänomens, kein neuer Befund.

### 2.2 Allgemeines Netz: nichts gefunden (Nachtrag 25.12. oben beachten)

Gesucht wurde nach mehreren Gruppen, Netzen und Metapopulationen mit Immunstufen, Kettentrick, Gamma- und Erlang-Verteilung, verteilter Verzögerung und „age of recovery“. Am nächsten liegen:

| Arbeit | Warum sie unseren Satz nicht enthält |
|---|---|
| Gatti, Como, arXiv 2604.21065 [V] | Netz, aber nur eine Immunstufe, dort ist die globale Aussage eine Vermutung |
| Liu, Li, Sun 2017, verteilte Verzögerung, doi 10.1155/2017/6376502 [V] | Verzögert ist die **Ansteckung** (Inkubationszeit im Überträger). Die Immunität hat nur eine Stufe. Einzelheiten in Abschnitt 3.5 |
| Liu, Sun, Li 2017, feste Verzögerung, doi 10.1186/s13662-017-1367-z [A] | Netz nach Zahl der Kontakte. Global nur unter hinreichenden Bedingungen. Ob Immunität oder Ansteckung verzögert ist, sagt der Abstract nicht |
| Huo, Yang, Xiang 2019, doi 10.1016/j.jfranklin.2019.03.034 [A] | Netz nach Zahl der Kontakte, Infektionsalter statt Immunstufen |
| Wanduku 2017, doi 10.1016/j.amc.2016.09.001 [nur Titel] | Netz mit verteilter Verzögerung und Zufallsstörungen, Inhalt unbekannt |
| Brauer, van den Driessche, Wang 2008, doi 10.1016/j.mbs.2008.05.001 [nur Titel] | Schwingungen bei verbundenen Orten, Inhalt unbekannt |
| Mehrgruppenmodelle mit verteilter Verzögerung (Li, Shuai, Wang 2010, doi 10.1016/j.jmaa.2009.09.017, und Nachfolger) [A] | Nach Abstract und Titel ist die Ansteckung verzögert, nicht der Verlust der Immunität |

Das Verfahren von 1981 überträgt sich nicht ohne Weiteres. Es führt das Modell auf **eine** Gleichung für die Infizierten zurück, im Netz sind es so viele wie Städte [E].

**Nachbar mit anderem Aufbau:** Röst, Tekeli 2020, doi 10.1016/j.amc.2020.125259 [A]. Dort hat die **Ansteckung** mehrere Stufen, eine Gruppe. Bis drei Stufen ist das Gleichgewicht immer stabil, ab vier nicht mehr.
Die Arbeit verallgemeinert auch Stabilitätssätze für SIRS und gehört in unsere Literaturliste.

### 2.3 Vorschlag für die Formulierung

> Für eine Stadt ist bekannt, dass das endemische Gleichgewicht bei einer oder zwei Immunstufen global stabil ist und dass ab drei Stufen Schwingungen möglich sind (Hethcote, Stech, van den Driessche 1981; Stech, Williams 1981;
> Thieme, van den Driessche 1999). Wir zeigen, dass zwei Stufen auch auf jedem stark zusammenhängenden Netz mit beliebigen Raten genügen, und geben eine Lyapunov-Funktion an.

## 3. Der gemeinsame Hauptsatz

### 3.1 Eine Stadt: teilweise bekannt

- **Mit Geburten und Tod durch die Krankheit, ohne Impfung und Sättigung: bekannt.** Thieme, van den Driessche, Theorem 5.1 [V], ohne Zusatzbedingung. Sie schließen damit ausdrücklich den Fall ab, den Mena-Lorca, Hethcote 1992 nur
  teilweise hatten. In Corollary 4.1 darf der Tod in der immunen Phase sogar beliebig verteilt sein.
- **Mit Impfung, allgemeiner Ansteckungsfunktion und Tod durch die Krankheit: wahrscheinlich bekannt.** Lahrouz, Omari, Kiouach, Belmaati 2012, doi 10.1016/j.amc.2011.12.024 [A]. Der Titel verspricht vollständige globale Stabilität. Die
  genauen Voraussetzungen kenne ich nicht.

### 3.2 Netz: teilweise bekannt, voller Satz nicht gefunden

| Arbeit | Zutaten | Was fehlt |
|---|---|---|
| Tang, Teng, Jiang 2015, doi 10.11650/tjm.19.2015.4205 [V] | Geburten, drei Sterberaten, nichtlineare Ansteckung | Impfung. Für R0 > 1 nur unter Zusatzbedingung (`2026-12-22_tang-teng-jiang.md`) |
| Muroya, Enatsu, Kuniya 2013, doi 10.1016/j.nonrwa.2012.11.005, und Muroya, Kuniya 2014, doi 10.1016/j.aml.2014.07.005 [V für 2014] | Geburten, Sterberaten | Impfung, Sättigung. Für R0 > 1 nur unter Zusatzbedingung |
| Enatsu, Kuniya, Muroya 2015, doi 10.3934/dcdsb.2015.20.3057 [A] | nichtlineare Ansteckung, Verzögerung, Rückfall | Bedingungen ungelesen |
| Han, Wang 2015, doi 10.1186/s13662-015-0628-y [A] | Sättigung, mehrere Gruppen, als Verallgemeinerung einer Arbeit von Lahrouz u. a. | Für R0 > 1 nennt der Abstract nur die **Existenz** eines Gleichgewichts, keine Stabilität |
| Ottaviano, Sensi, Sottile, arXiv 2202.02993 [T] | Impfung, mehrere Gruppen | Global nur unter Bedingungen |
| doi 10.1007/s12190-026-02864-2 (2026) [A] | mehrere Gruppen | Global nur unter Zusatzbedingung. Der Fall ohne sie heißt dort offen |
| Barman, Mishra 2025, arXiv 2503.17529 [T] | Impfung, Netz | Der Beweis setzt den Verlust der Immunität auf null |
| Hu u. a. 2019, doi 10.3934/mbe.2019286 [A] | Geburten, Netz nach Zahl der Kontakte | Global nur unter Bedingungen |
| Liu, Li, Sun 2017, doi 10.1155/2017/6376502 [V] | **Impfung** und Verlust der Immunität, Netz nach Zahl der Kontakte, verzögerte Ansteckung | Geburten, Todesfälle, Sättigung in der Zahl der Infizierten. Für R0 > 1 nur unter zwei Zusatzbedingungen (Abschnitt 3.5) |
| Fan 2014, doi 10.1155/2014/154725 [V] | Geburten, drei Sterberaten, Zufallsstörungen | Ohne Störung kein eigener Satz, nur der von Muroya u. a. 2013 mit dessen Zusatzbedingung (Abschnitt 3.5) |
| **Luo, Zhang, Teng, Zheng 2021**, doi 10.1016/j.matcom.2020.11.002 [A] | mehrere Gruppen, nichtlineare Ansteckung, Verlust der Immunität | **Offen.** Der Abstract nennt für R0 > 1 keine Zusatzbedingung (`2026-12-22_luo-2021.md`). Impfung erwähnt er nicht |

**Stütze dafür, dass die Frage noch offen war:** Ducasse, Laborde, arXiv 2402.00405 (2024) [T], behandeln SIRS mit Diffusion in ungleichmäßiger Umgebung. Sie beweisen das Einpendeln nur bei schnellem Immunitätsverlust und vermuten, dass die
Bedingung unnötig ist. Das ist ein anderes Modell.

### 3.3 Einordnung

Neu wäre nicht eine der Zutaten, sondern dass sie auf dem Netz **zusammen und ohne Zusatzbedingung** gelten. Sagt Luo u. a. 2021 dasselbe ohne Zusatzbedingung, dann bliebe vom Hauptsatz vor allem die Impfung, der Fall ohne Geburten (falls
dort ausgeschlossen) und der Beweis in Lean [E].

### 3.4 Vorschlag für die Formulierung

> Für eine Population sind entsprechende Sätze bekannt. Für mehrere Gruppen kennen wir Beweise nur unter Zusatzbedingungen. Luo u. a. (2021) kündigen für ein verwandtes Modell mit Diffusion ein ähnliches Ergebnis an. Den Volltext konnten wir
> nicht einsehen.

### 3.5 Liu, Li, Sun 2017 und Fan 2014 im Volltext [V]

Die Prüfung der Beweise ist meine eigene Rechnung [E], von niemandem gegengelesen. Raten sind in unsere Bezeichnungen übersetzt.

**Liu, Li, Sun 2017** (Math. Probl. Eng. 2017, 6376502)

- **Modell:** Gruppe k sind alle Personen mit k Kontakten. x' = −λ(k) x Θ_f − νx + δz, y' = λ(k) x Θ_f − γy, z' = γy + νx − δz mit x + y + z = 1. Θ_f ist der Mittelwert der Infizierten aus der Vergangenheit, gewichtet mit f. Alle Gruppen
  haben **dieselben** Raten γ, δ, ν und spüren **denselben** Ansteckungsdruck Θ. Es ist also ein sehr spezielles Netz (Matrix vom Rang eins).
- **Sätze:** R0 < 1: alles läuft zum krankheitsfreien Zustand (Theorem 2, R0 = 1 fehlt). R0 > 1: die Infektion bleibt (Theorem 4). R0 > 1 **und ν < γ und y_k* < δν/((δ + ν)γ) in jeder Gruppe**: alles läuft ins endemische Gleichgewicht
  (Theorem 5). Die letzte Bedingung ist ohne Impfung (ν = 0) nie erfüllt. Der Satz sagt also **nichts** über das Modell ohne Impfung.
- **Verhältnis zum Hauptsatz:** Ohne Verzögerung ist das Modell ein Sonderfall unseres Hauptsatzes, und dieser braucht keine der beiden Bedingungen. Mit Verzögerung ist es bei uns nicht enthalten. Die Autoren zeigen eine Rechnung mit ν > γ, in der
  sich das Modell trotzdem einpendelt, und schreiben, ihr Theorem 5 lasse sich verbessern. Für die Immunen verwenden sie ein Quadrat, nicht G(z).
- **Verhältnis zu zwei Immunstufen:** keines. Die Verzögerung betrifft die Ansteckung.
- **Decken die Beweise die Aussagen?**
  - Theorem 5: Die Rechnung mit V stimmt im Kern. Ich komme auf dieselbe Ungleichung (35), und die Bedingungen werden genau für den letzten Schritt gebraucht. Es gibt Druckfehler: ein Vorzeichen in (31), λ(l) statt λ(k), falsche Verweise.
    Eine Lücke bleibt: V enthält ln y über die ganze Vergangenheit und kann unendlich sein, wenn y dort null war. Zugelassen sind solche Starts.
  - Theorem 2: Die gedruckte Rechnung (19) vermengt zwei Integrationsvariablen (Θ(t − 2u)) und stimmt so nur für eine feste Verzögerung. Die Aussage selbst lässt sich reparieren, mit Θ + R0 γ ∫ f(u) ∫_{t−u}^{t} Θ(s) ds du statt V.
  - Theorem 4: Der Beweis nennt die Lösungsabbildung für t > 0 kompakt. Bei unbegrenztem Gedächtnis stimmt das im Allgemeinen nicht, dieser Schritt ist also nicht belegt.

**Fan 2014** (Abstr. Appl. Anal. 2014, 154725)

- **Modell:** das von Muroya, Enatsu, Kuniya 2013: mehrere Gruppen, Geburten, drei Sterberaten mit μS ≤ min(μI, μR), einfache Ansteckung, keine Impfung, keine Sättigung, eine Immunstufe. Dazu kommt ein Zufallsrauschen, das im Gleichgewicht verschwindet.
- **Sätze:** Theorem 2 ist **zitiert**, nicht neu bewiesen: globale Stabilität für R0 > 1 unter der Bedingung **μS S* ≥ δR*** in jeder Gruppe. Theorem 5 behauptet Stabilität „in the large“ mit Rauschen, unter derselben Bedingung und zusätzlich (21): schwaches
  Rauschen und eine weitere Ungleichung zwischen den Raten.
- **Verhältnis zu unseren Ergebnissen:** nimmt nichts vorweg. Die Arbeit bestätigt nur, dass 2014 für das Modell ohne Rauschen die Zusatzbedingung üblich war.
- **Deckt der Beweis die Aussage?** Bei Theorem 5 **nicht**. In (40) bleibt ein Term dritter Ordnung, Σ a_k β_kj u_k v_k v_j. Er wird als „klein“ gegen die quadratischen Terme behandelt. Das gilt nur nahe am Gleichgewicht, nicht für beliebige Starts. Gezeigt
  ist damit höchstens lokale Stabilität. Ob die globale Aussage falsch ist, habe ich nicht untersucht. Für uns ist das ohne Folge.

## 4. Fehlende Volltexte, nach Wichtigkeit

Nur zur Übersicht für Justus. Bibliothek und Fernleihe entfallen vorerst.

1. **Luo, Zhang, Teng, Zheng 2021**, doi 10.1016/j.matcom.2020.11.002. Davon hängt ab, ob der Hauptsatz für Netze mit Geburten schon veröffentlicht ist.
2. **Lahrouz, Omari, Kiouach, Belmaati 2012**, doi 10.1016/j.amc.2011.12.024. Davon hängt ab, ob der Hauptsatz für eine Stadt samt Impfung und Sättigung ganz bekannt ist.
3. **Enatsu, Kuniya, Muroya 2015**, doi 10.3934/dcdsb.2015.20.3057. Davon hängt ab, wie nah der beste ältere Mehrgruppensatz mit nichtlinearer Ansteckung an unserem liegt. Der bisherige Link gab bei Justus einen Fehler 404.
4. **Stech, Williams 1981**, doi 10.1007/BF00275827. Davon hängt nur die genaue Fundstelle ab. Dass der Fall einer Stadt bekannt ist, belegt schon Thieme, van den Driessche.
5. **Hethcote, Stech, van den Driessche 1981**, doi 10.1137/0140001. Davon hängt ab, welche Zahlenbeispiele für drei Stufen es dort schon gibt.
6. **Wanduku 2017**, doi 10.1016/j.amc.2016.09.001. Davon hängt ab, ob es doch einen Netzsatz mit verteilter Immunitätsdauer gibt. Bisher spricht nur der Titel dafür.
7. **Röst, Tekeli 2020**, doi 10.1016/j.amc.2020.125259. Davon hängt ab, was über mehrere Ansteckungsstufen mit Immunität in einer Stadt bekannt ist.
8. **Brauer, van den Driessche, Wang 2008**, doi 10.1016/j.mbs.2008.05.001. Davon hängt ab, ob Schwingungen durch die Verbindung zweier Orte schon beschrieben sind, wie in unserem Beispiel mit zwei Städten und drei Stufen.

9. **Liu, Sun, Li 2017** (feste Verzögerung), doi 10.1186/s13662-017-1367-z. Davon hängt wenig ab: Es ist die Schwesterarbeit zu Liu, Li, Sun 2017, vermutlich mit ähnlichen Bedingungen.

**Erledigt:** Liu, Li, Sun 2017 und Fan 2014, von Justus geliefert.

## 5. Suchweg und Lücken

- zbMATH-Titelsuchen zu SIRS mit Gruppen, Netzen, Impfung, Verzögerung, Immunität und Infektionsalter. Semantic Scholar: Suchen zu mehreren Gruppen, Impfung und Netzen sowie die Arbeiten, die Stech, Williams 1981 und Hethcote u. a. 1981
  zitieren. alphaXiv und Websuche zu Immunstufen auf Netzen.
- Drei Suchen bei Semantic Scholar mit „distributed immunity“, „age of recovery“ und „Erlang“ für Netze gaben **keine Antwort** (Dienst überlastet oder kein Treffer, nicht unterscheidbar). alphaXiv und die Websuche deckten dieselbe Frage ab
  und fanden nichts.
- Meist wurden nur Titel und Abstracts gelesen. Ein Satz, der in einer Arbeit mit anderem Titel als Sonderfall steckt, kann übersehen sein. Chinesisch- und russischsprachige Arbeiten sind kaum erfasst.
- Die Beweise dieses Projekts wurden hier nicht geprüft.

## 6. Was andere Dateien betrifft

Nicht von mir geändert, weil nicht mein Auftrag: `verallgemeinerung/immunstufen/SATZ.md`, Abschnitt 7, nennt Satz 3, Teil 1 „wahrscheinlich ganz oder teilweise bekannt“ und kennt Thieme, van den Driessche nicht. `IMMUNSTUFEN_LEAN.md` sagt,
die Neuheit sei nicht geprüft. Beide sollten auf Abschnitt 2 dieser Notiz verweisen.
