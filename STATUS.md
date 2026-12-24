# Status

Eine Bildschirmseite. Führt der Koordinator. Stand 24.12.2026, Runde 10 von 12. Die Kriterien aller Stufen bis 4 sind seit Runde 3 erfüllt.

**Vorgeschlagene Kernergebnisse** (von Justus noch nicht bestätigt), in Lean bewiesen und geprüft, soweit nicht anders vermerkt:

1. **Der gemeinsame Hauptsatz:** Das ganze Schwellenverhalten gilt in einem Netzmodell mit Geburten, drei Sterberaten, Impfung und Sättigung zugleich. Die Vermutung von Gatti und Como ist darin enthalten.
   Seit Runde 7 auch mit beliebigen Sterberaten. Dass bei R0 > 1 jeder Verlauf ins Gleichgewicht läuft, ist dann unter einer Zusatzbedingung bewiesen: Es genügt zum Beispiel, dass Empfängliche höchstens doppelt so schnell sterben wie Infizierte und Immune und nicht sehr schnell geimpft wird.
   **Ganz ohne Bedingung ist das falsch**, seit Runde 8 auch in Lean bewiesen und geprüft: In einem Netz aus 400 Städten mit medizinisch sinnlos extremen Raten gibt es einen Verlauf mit Infektion, der nie zur Ruhe kommt. Geprüft hat das bisher nur dasselbe KI-Modell. Auch dass wenigstens **fast jeder** Verlauf ins Gleichgewicht läuft, stimmt ohne Bedingung wohl nicht. Das ist nur gerechnet, nicht bewiesen (siehe unten).
2. **Die Grenze bei den Immunstufen:** Mit zwei Stufen gilt der Satz in jedem Netz (ohne Geburten). Mit drei Stufen ist er im Allgemeinen falsch, schon in einer Stadt.
   **Für eine Stadt ist diese Grenze laut Literatur seit Langem bekannt** (Beleg: eine Arbeit von 1999, von nur einer KI-Sitzung als ausgelesener Text gelesen). Neu sein könnte nur die Aussage für Netze: Zwei Stufen reichen auch bei beliebig vielen verbundenen Städten.
3. **Vermutung 15** (Ottaviano, Sensi, Sottile, arXiv 2109.05122) **für beliebig viele verbundene Städte, ohne Bedingung an die Raten**, neu in Runde 10: das ganze Schwellenverhalten mit Impfung und zwei ansteckenden Stadien. Alle Raten dürfen je Stadt verschieden sein, auch lebenslange Immunität ist erlaubt.
   Vorausgesetzt ist nur, dass man beide Stadien verlässt (α > 0, γ + μ > 0), dass in jeder Stadt neue Empfängliche nachkommen (δ + μ > 0), dass das Netz zusammenhängt (jede Stadt kann jede erreichen) und dass Neugeborene nicht geimpft werden. Bei R0 > 1 gilt es für jeden Verlauf, bei dem am Anfang noch jemand andere anstecken kann. Wie lange das Einpendeln dauert, sagt der Satz nicht, vorher können Wellen kommen.
   **Erweitert um Todesfälle durch die Krankheit und geimpfte Neugeborene** (24.12., `fatalTheorem`): Ohne solche Todesfälle bleibt es ohne Bedingung an die Raten. Mit ihnen muss jede betroffene Stadt eine Bedingung erfüllen. Es genügt zum Beispiel lebenslange Immunität, oder dass man aus dem zweiten Stadium genesen kann und nur Neugeborene geimpft werden. Für R0 > 1 ist auch sonst bewiesen, dass es genau ein Gleichgewicht mit Infektion gibt, nur nicht, dass alles dorthin läuft (`unconditionalTheorem`).
   **Für eine einzelne Stadt waren andere vor uns:** Drei GitHub-Konten haben dafür öffentlich Lean-Beweise vorgelegt, nach eigener Angabe vollständig und unter ähnlichen Voraussetzungen, laut Commit-Daten am 15. und 16.12.2026. Unsere ersten Lean-Commits dazu sind vom 23.12. Wir haben ihren Quelltext durchgesehen, ihn aber weder übersetzt noch nachgeprüft (`literatur/2026-12-23_vermutung-15-netz-langsame-impfung.md`, Abschnitt 8.3).
   Mit Todesfällen gibt es für eine Stadt mehr Vorarbeit, wichtig ist Lu und Lu 2018 (nur Abstract gelesen, `literatur/2026-12-24_netz-todesfaelle.md`).
   Für Netze fanden wir in einer begrenzten Suche keinen Satz für alle Raten. Teile sind bekannt, bei gleichen Raten in allen Städten etwa lebenslange Immunität, und gleich schnelle Genesung in beiden Stadien unter zwei Bedingungen. Belegt ist die Neuheit nicht.

„Schwellenverhalten“ heißt: Bei R0 ≤ 1 stirbt die Infektion aus. Bei R0 > 1 gibt es genau ein Gleichgewicht mit Infektion, es ist stabil, und jede Lösung, die mit Infektion startet, läuft dorthin.

## In Lean bewiesen und geprüft

| Modell, beliebig viele Städte, wo nicht anders genannt | Lean, Ordner `lean/SIRS/` | Klartext | Prüfung |
|---|---|---|---|
| **Gemeinsamer Hauptsatz** | `Unified/` | `verallgemeinerung/HAUPTSATZ_LEAN.md` | `pr-071` |
| **Hauptsatz mit beliebigen Sterberaten**, alle Verläufe nur unter Bedingung (Z) oder (B) | `Unordered/` | `verallgemeinerung/ohne-ordnung/LEAN.md` | `pr-126`, engere Fassung `pr-114` |
| **Gegenbeispiel ohne Bedingung**, 400 Städte | `Unordered/Counterexample/` | `verallgemeinerung/ohne-ordnung/grenzuebergang/BEWEIS.md`, `zertifikat/ZERTIFIKAT.md` | `pr-146`, Teile `pr-140`, `pr-140-lean` |
| **Vermutung 15**, eine Stadt | `VaccinatedStages/` | `verallgemeinerung/vermutung-15-ganz-lean/LEAN.md` | `pr-125`, Teilfall `pr-113` |
| **Vermutung 15 für Städtenetze, alle Raten** (`everyNetworkTheorem`) | `VaccinatedNetwork/` | `verallgemeinerung/impfung-netz-alle-raten-lean/BEWEIS.md` | `netzsatz-ohne-bedingungen-lean`, Vorstufen `netzsatz-lebenslang-lean`, `netzsatz-einfach-lean`, `pr-165`, `pr-160` |
| **Netzsatz mit Todesfällen und geimpften Neugeborenen**, bei Todesfällen unter (A), (B) oder (C) je Stadt (`fatalTheorem`, `unconditionalTheorem`) | `FatalNetwork/` | `verallgemeinerung/netzsatz-todesfaelle-lean/BEWEIS.md` | `pr-196` |
| **Zwei Varianten, ein Beispiel mit drei Städten:** genau ein gemeinsames Gleichgewicht, nicht stabil, jede Variante allein pendelt sich ein, jede kann bei der anderen eindringen (`threeCityTheorem`) | `TwoVariants/` | `verallgemeinerung/zwei-varianten-lean/BEWEIS.md` | `pr-213`, Aussage vorab `pr-213-aussage` |
| **Zwei Immunstufen**, dazu Gegenbeispiel mit drei Stufen | `ImmuneStages/` | `verallgemeinerung/IMMUNSTUFEN_LEAN.md` | `pr-062` |
| Zwei ansteckende Stadien (κ ≤ γ), dazu Gegenbeispiel mit drei Stadien | `TwoStage/` | `verallgemeinerung/LEAN.md` | `pr-048` |
| Beliebig viele Infektionsstadien, gleiche Genesungsrate in allen Stadien einer Stadt | `Stages/` | `verallgemeinerung/STADIEN_LEAN.md` | `pr-054` |
| Grundmodell; mit Geburten; mit Latenzzeit | `Threshold/`, `Demography/`, `Latency/` | `stufe4/schwellensatz/LEAN.md`, `erweiterung/LEAN.md` | `pr-034`, `pr-037`, `pr-037-latenzzeit` |

- Die genauen Voraussetzungen stehen im Klartext. Beim gemeinsamen Hauptsatz (`Unified/`) sterben Empfängliche höchstens so schnell wie Infizierte und Immune. Wo schneller geimpft als genesen wird, sterben Immune zudem höchstens so schnell wie Infizierte.
- Die Gegenbeispiele mit drei Stufen oder Stadien zeigen in Lean nur, dass das Gleichgewicht nicht stabil ist. Beim Gegenbeispiel mit 400 Städten ist es umgekehrt: Das Gleichgewicht ist stabil, aber mindestens ein Verlauf läuft gegen keinen Zustand. Wie viele Starts das tun, sagt der Satz nicht.
- `pr-196` prüft den Commit c3996b9. Gemergt ist 31640e8, `lean/SIRS` ist dort unverändert, der Prüfer hat den Unterschied gelesen und sein Urteil bestätigt. Beide GitHub-Prüfungen waren an 31640e8 grün.
- Zum Beispiel mit zwei Varianten: „Eindringen“ heißt, dass die neue Variante am Anfang wächst, gewichtet nach Städten gezählt. Die einfache Fallzahl kann zuerst sinken. Was auf Dauer geschieht, sagt der Satz nicht.
- Bei Vermutung 15 für Städtenetze ist ein zweites Beispiel (`Mixed.lean`) nicht unabhängig gelesen, es stammt vom Prüfer selbst. Kein Hauptsatz benutzt es.
- Ältere Sonderfälle und Bausteine: `pr-002`, `pr-009`, `pr-010`, `pr-013`, `pr-014`, `pr-019`, `pr-026`.

## Gegenbeispiele außerhalb von Lean

**Zwei Varianten im Städtenetz** (`verallgemeinerung/zwei-varianten/ERGEBNIS-RUNDE-2.md`, `pr-206`), geprüft, das Beispiel mit drei Städten inzwischen auch in Lean (siehe Tabelle): Mit zwei Varianten, die gegenseitig voll immunisieren, überträgt sich der Hauptsatz nicht. In einem Beispiel mit drei und einem extremen mit zwei Städten gibt es genau ein Gleichgewicht mit beiden Varianten, und es ist instabil, obwohl jede in das Gleichgewicht der anderen eindringen kann. Infektion und Immunität dauern dort in allen Städten und bei beiden Varianten gleich lange. Zwei unabhängig geschriebene Programme rechneten das exakt mit Brüchen.
Dass sich die Varianten danach dauerhaft abwechseln (bei drei Städten rund 355 Infektionsdauern), ist nur simuliert und kommt in Lean nicht vor. Ob der Effekt bekannt ist, ist offen: Chen und Wu 2026 ist ungelesen, und eine Suche hat ein Sicherheitsfilter gestoppt. Die Sätze für eine Variante sind nicht betroffen.

**Zum Gegenbeispiel mit 400 Städten, Satz G** (`verallgemeinerung/ohne-ordnung/gegenbeispiel/SATZ.md`, `pr-135`), geprüft: gleicher Ring, andere Raten, dazu eine periodische Welle. Beweis von Hand, gestützt auf zwei unabhängig geschriebene Programme mit Fehlerschranken. Ein milderes Beispiel mit 800 Städten ist nur numerisch bestätigt (`pr-135-numerik`). Dort ist die Welle instabil: Nach jeder gerechneten Störung lief alles ins Gleichgewicht.
Dass eine Infektion trotz stabilen Gleichgewichts dauerhaft schwingen kann, ist für eine Bevölkerung mit anderem Modell schon bekannt (2025, numerisch, `pr-137`).

## Nur gerechnet, kein Beweis

**Stabile Welle in 600 Städten** (`verallgemeinerung/ohne-ordnung/fast-jeder/BERICHT.md`, `pr-154`), neu in Runde 9: Bei festen, medizinisch sinnlosen Raten kehren kleine Störungen zur Welle zurück. Trifft das zu, läuft dort nicht einmal fast jeder Verlauf ins Gleichgewicht. Eine zweite Sitzung fand dieselbe Welle mit eigenen Programmen.
Der Einzugsbereich ist klein: Nach 10 % Störung kam die Welle in 11 von 11 Läufen zurück, nach 30 % in 2 von 11. Status „vermutet“.

**Andere Immunitätsverläufe** (`verallgemeinerung/schutzkurven-netz/BERICHT.md`), ungeprüft: Das für eine Stadt bekannte strengere Kriterium reicht im Netz laut Rechnung nicht, dort bleibt neben dem Gleichgewicht eine Welle bestehen. Was für die Schutzkurven von Hand bewiesen ist, steht unten (`schutzkurven-vermutung`).

**Impfen und Dauerwellen** (`wellen-impfung/BERICHT.md`), neu in Runde 10: In allen Rechnungen senkte Impfen im Mittel die Zahl der Infizierten. Dass es Dauerwellen erst auslöst, kam nur in wenigen, empfindlichen Beispielen vor. Für Impfpläne taugt das nicht.

**Jahreszeiten** (`jahreszeiten/BERICHT.md`, `pr-186`), Nachtrag zu Runde 10: Schwankt die Ansteckung übers Jahr, gibt es im Allgemeinen nicht den einen Jahresrhythmus, es können zwei stabile nebeneinander bestehen. Im Wesentlichen bekannt, Ausbau nicht empfohlen.

## Von Hand bewiesen und gegengelesen, Status „behauptet“

Kein Prüfer fand einen Fehler, der einen Kernbeweis umwirft. Ohne Lean gilt das nach Protokoll nicht als geprüft. Ordner in `verallgemeinerung/`, wo nicht anders genannt.

- **Infektionsverläufe** (`infektionsverlauf`, `pr-046`), **Immunstufen** mit der genauen Grenze für eine Stadt (`immunstufen`, `pr-047`), **Sättigung** mit schwächeren Bedingungen (`saettigung`, `pr-052`).
- **Geschwindigkeit** des Einpendelns (`geschwindigkeit`, `pr-055`), **Impfung** (`impfung`, `pr-056`), **Todesfälle** durch die Krankheit (`todesfaelle`, `pr-057`), Hauptsatz unter schwächerer Bedingung (`hauptsatz`, `hauptsatz-handbeweis`, `pr-093-handbeweis`).
- **Impfung mit zwei ansteckenden Stadien in mehreren Städten:** Handbeweise für alle Raten (`impfung-netz-alle-raten`, `pr-166`, und `impfung-netz-kappa-gross`, `netz-kappa-gross`), aufgebaut auf `impfung-netz` (`pr-123`) und `impfung-netz-langsam` (`pr-153`). Der Satz selbst steht in Lean.
- **Impfen und wiederkehrende Wellen**, neu in Runde 10 (`wellen-impfung`, `pr-163`), ein Modell ohne Jahreszeiten und neue Varianten: Macht der Schutz nach Infektion das Gleichgewicht nie instabil, dann tut es Impfen in einer Stadt auch nicht. Das betrifft nur kleine Störungen. Der Beweis ist kurz und vielleicht bekannt.
- **Netzsatz mit Todesfällen durch die Krankheit:** Gesamttext `todesfaelle-netz-gesamt` (`netzsatz-todesfaelle-gesamt`), aufgebaut auf `todesfaelle-netz` (`netzsatz-todesfaelle`) und `todesfaelle-netz-schnelle-genesung` (`netzsatz-todesfaelle-schnelle-genesung`). Der Satz selbst steht in Lean.
  Eine Erkundung davor (`todesfaelle-zwei-stadien`, `pr-184`): Bei Ansteckung nach Anteil gibt es Gegenbeispiele mit extremen Raten, nur gerechnet.
- **Netzsatz mit geimpften Neugeborenen und Einschleppung von außen** (`netzsatz-reisende`, Prüfberichte `netzsatz-reisende` und `netzsatz-todesfaelle-neugeborene`): Geimpfte Neugeborene ändern nichts, solange neue Empfängliche entstehen (inzwischen in Lean). Kann die Einschleppung jede Stadt erreichen, gibt es keine Schwelle mehr, es pendelt sich aber ein. **Ziehen Menschen zwischen Städten um, gilt der Satz im Allgemeinen nicht:** Gegenbeispiel mit fünf Städten, von zwei Programmen exakt bestätigt, inzwischen auch mit weniger (siehe Umzug unten).
- **Vier Erkundungen vom 24.12.**, Phase 3, alle von einer anderen Sitzung desselben KI-Modells nachgerechnet:
  - **Zwei Varianten bleiben beide** (`zwei-varianten-beide-bleiben`, `pr-218`): Kann jede in das Gleichgewicht der anderen eindringen, bleiben im Modell beide auf Dauer in jeder Stadt, auch im Drei-Städte-Beispiel. Die Untergrenze kann winzig sein. Gibt es nur ein gemeinsames Gleichgewicht und wachsen dort kleine Abweichungen exponentiell, pendelt sich fast kein Start ein.
  - **Umzug** (`umzug`, `pr-217`): Schon drei Städte können dauerhaft schwingen, auch wenn alle gleich schnell umziehen (exakt gerechnet, zwei Programme). Es pendelt sich ein, wenn man sich nur zu Hause ansteckt und selten genug umzieht, unter weiteren Voraussetzungen.
  - **Todesfälle, die offenen Fälle** (`todesfaelle-netz-luecken`, `pr-219`): Unter Zusatzbedingungen gilt der Satz jetzt auch dort. Ohne sie ist er im Allgemeinen falsch: Es gibt Netze, in denen geimpft wird, Immune zusätzlich sterben und eine Welle ewig umläuft, bei unrealistischen Raten. Das Zahlenbeispiel mit 600 Städten ist nur gerundet gerechnet.
  - **Schutzkurven** (`schutzkurven-vermutung`, `pr-222`): Entscheidet bei jeder Genesung der Zufall neu, wie schnell der Schutz verloren geht, und bleibt das Risiko danach gleich, pendelt sich jedes Netz ein. Verletzt eine Stadt die Bedingung an die Schutzkurve, gibt es Raten und ein Netz mit instabilem Gleichgewicht. Jede Phase sicheren Schutzes verletzt sie. Die übrigen Kurven sind offen.
- **Tempo des Einpendelns und Impfen** (`einpendeln-wellen`, `pr-182`): Impfen macht die Wellen niedriger, zur Ruhe kommt es dadurch eher später. Zwei kurze Handbeweise, Ausbau nicht empfohlen.
- **Hauptsatz für eine Stadt mit beliebigen Sterberaten**, ohne Zusatzbedingung (`literatur/2026-12-23_volltexte-huang-thieme.md`, Abschnitt 4, `pr-111`). Die Methode dahinter ist bekannt.
- Handbeweise zu den neuen Lean-Sätzen: `ohne-ordnung` (`pr-102`, `pr-121`), `vermutung-15-ganz` (`pr-117`).
- **Aus Runde 6, für Netze:**
  - **Frage von Tang, Teng und Jiang** (2015), bei gleichen Sterberaten bejaht (`allgemeines-f`, `pr-089`). **Todesfälle bei Ansteckung nach Anteil** (`todesfaelle-anteil`, `pr-090`), für eine Stadt sehr wahrscheinlich seit 2004 bekannt.
  - **Frage von Li u. a.** (2026, `gruppengroesse`, `pr-099`): ohne Todesfälle durch die Krankheit ja, mit ihnen im Allgemeinen nein. Exakte Gegenbeispiele, eines davon gegen Theorem 2 der Arbeit. Der Effekt dahinter ist im Grundsatz seit 1989 bekannt.
    Ausdrückliche Bedingungen an die Todesraten, bei Kontakten nur nach Gruppengröße (`gruppengroesse-todesraten`, `pr-108`): Bei gleichen Raten in allen Gruppen ist das Gleichgewicht bei jeder Todesrate eindeutig und stabil. Für jeden Verlauf ist die Schranke zu streng, um praktisch etwas zu sagen.
- Ansteckung schon im ersten Stadium (`erweiterung/SATZ.md`, Modell C, `pr-035`) und zwei Handbeweise der Vermutung (`pr-023`, `pr-024`).

## Offen

- **Hauptsatz bei beliebigen Sterberaten, R0 > 1, mehrere Städte:** Offen ist, wo zwischen (Z), (B) und den extremen Raten des Gegenbeispiels die Grenze liegt. Die stabile Welle in 600 Städten ist nicht bewiesen.
- **Netzsatz mit Todesfällen, R0 > 1:** Die drei bisher offenen Fälle sind teilweise geklärt (`todesfaelle-netz-luecken`, siehe oben). Wird nach der Geburt geimpft und sterben Immune häufiger als Kranke, ist der Satz im Allgemeinen falsch. Offen bleibt vor allem langsames Impfen, wenn erstes Stadium und Immunität beide deutlich kürzer sind als das zweite Stadium. Kein Gegenbeispiel kennen wir, wenn in keiner Stadt ohne (A), (B) und (C) zugleich nach der Geburt geimpft wird und Immune zusätzlich sterben.
- **Nicht vom Netzsatz in Lean erfasst:** Einschleppung (oben von Hand), Umzug, Jahreszeiten, Immunität, die nicht mit fester Rate nachlässt. Außerdem offen: zwei Immunstufen mit Geburten.
- **Neuheit ist für kein Ergebnis belegt** (`literatur/2026-12-22_kernergebnisse.md`). Der Hauptsatz ist für eine Stadt teilweise bekannt. Für Netze fanden wir nur Sätze unter Zusatzbedingungen.
  Im Volltext ungelesen und möglicherweise vorwegnehmend, zum Hauptsatz: Lahrouz u. a. 2012, Fan u. a. 2018 (auch zum Netzsatz, ebenso Thieme 1983, beide zum Sonderfall mit nicht ansteckendem erstem Stadium), Muroya u. a. 2015, Yang u. a. 2017. Zu Vermutung 15 nur in Auszügen gelesen: Essak und Boukanjime 2023, Li, Chen und Zhang 2024. Zu Runde 6: Hethcote und Thieme 1985, Thieme 1985 (`2026-12-22_gruppengroesse.md`, `2026-12-22_ohne-ordnung.md`).
  **Luo u. a. 2021 ist jetzt im Volltext gelesen** (`literatur/2026-12-24_luo-2021-volltext.md`): Die Konvergenz bei R0 > 1 steht dort nur für lebenslange Immunität, unser Hauptsatz ist nicht vorweggenommen. Ein Teil des Satzes mit zwei ansteckenden Stadien war dort schon bekannt, bei reiner Latenzzeit mit Geburten: das Aussterben bei R0 ≤ 1 und dass es bei R0 > 1 ein Gleichgewicht gibt.
  Teile sind bekannt, etwa die Funktion für die Immunen bei einer Population und Wellen durch viele Stufen.
- **Kein Mathematiker hat etwas davon gelesen.** Beweise, Prüfungen und Texte stammen von KI. Verfasser und Prüfer sind dasselbe Modell (Claude Opus 5.6) und können dieselben blinden Flecken haben.
- **Palomar:** Einreichen kann nur Justus. Palomar nimmt laut Justus nur eine Einreichung je Repo auf einmal.
  **Reihenfolge** (Justus, 24.12.): zuerst Eintrag 1, nach dessen Registrierung der Netzsatz. Eintrag 1 ist eingereicht, aber noch nicht registriert (Stand 24.12., 17:39 Uhr Berliner Zeit). Laut Justus kann das ein paar Tage dauern.
  **Eintrag 1**, viele Städte mit dem Gegenbeispiel als zehntem Satz (`pr-129`, `palomar-eintrag1-gegenbeispiel`, `pr-179`): auf `main`, Text von Justus freigegeben, auch der neue Satz zu Luo u. a. 2021 (Pull Request 203). Eingereicht hat Justus am 24.12. um 14:28 Uhr Berliner Zeit den Commit `16afc5e782302bdff072b0251a867faf3c310206`, beide Prüfungen sind dort auf `main` grün. Palomars Prüflauf war erfolgreich, das Gutachten enthält laut Justus keine Kritik, die Registrierung ist seit 15:14 Uhr beantragt (laut Statusseite). Eine Nummer gibt es noch nicht. `f152cfa` und `af20c23` sind es nicht.
  Eine begrenzte Suche in öffentlichen Lean-Repos (`literatur/2026-12-24_lean-repos.md`, `pr-183`) fand für Netze nichts, was Eintrag 1 vorwegnimmt. Für eine Stadt bei R0 > 1 enthält ein fremder Beweis dessen Satz (2) ganz, zwei weitere nur für einen Teil der Starts. Nachgeprüft haben wir sie nicht.
  **Netzsatz**, Vermutung 15 für beliebig viele Städte (Pull Request 164, `pr-164`, `netzsatz-eintrag-fassung-2`), tritt an die Stelle von Eintrag 2. Er ist auf `main`, **der Commit `5370575` soll aber nicht eingereicht werden** (Justus weiß das): Der Begleittext sagt, uns sei in den offenen Fällen kein Gegenbeispiel bekannt. Das stimmt seit `pr-219` nicht mehr. Sätze und Lean-Beweise sind nicht betroffen. Der neue Wortlaut liegt Justus zur Freigabe vor, danach gibt es einen neuen Commit. Eingereicht wird erst nach der Registrierung von Eintrag 1 und einer letzten Suche in fremden Lean-Repos.
  Die Suche vom 24.12. fand zwei weitere fremde Lean-Beweise zum Malaria-Modell von Ross und Macdonald (11. und 17.12.). Einer gibt einen Beweis für einen Fall an, den unser Satz nicht abdeckt. Der Eintrag nennt beide und sagt für solche Fälle „nicht bewiesen“ statt „offen“. Nachgeprüft haben wir sie nicht. Den ganzen Netzsatz fand die Suche nirgends, sie hat aber Lücken.
  **Zwei Varianten:** keine Einreichung, solange zwei bestimmte Arbeiten ungelesen sind (Justus, 24.12.). Qiu u. a. 2013 ist inzwischen gelesen (`pr-218`), Chen und Wu 2026 fehlt noch.
  **Eintrag 2**, Vermutung 15 für eine Stadt (`pr-128`): von Justus am 24.12. um 6:40 Uhr zurückgezogen, bevor er registriert war. Er wird nicht neu eingereicht. Grund sind die früheren fremden Beweise, siehe oben: Im Abstract stand, wir hätten keine frühere Lösung gefunden.
  Dot las den zehnten Satz (`gegenlesen-dot-3`), prüfte nach eigener Angabe die Zahlen mit einem eigenen Programm und fand keinen mathematischen Fehler, nur Textpunkte. Lean lief dort nicht.
  Dot las zuvor den Satz mit beliebigen Sterberaten samt Handbeweis (`gegenlesen-dot-2`) und Vermutung 15 (`gegenlesen-dot-vermutung-15`), ohne Lean-Lauf. Eine kleine Lücke im Handbeweis zu Eintrag 1 ist geschlossen, der Lean-Beweis war nicht betroffen. Gemini las jeweils nur die Metadaten.
  Dot (ChatGPT) las die acht Aussagen und Texte der Grundfassung (`gegenlesen-dot`), Gemini 4 Neon nur Titel und Abstract (`gegenlesen-gemini`). Beide verlangten nur Änderungen am Text, sie sind eingearbeitet.
  GPT 6.2 Sol las die acht Lean-Aussagen (`gegenlesen-gpt`) und den Handbeweis des Hauptsatzes (`gegenlesen-hauptsatz`), **nicht** die Lean-Beweise und nicht die übrigen Handbeweise. Lean lief dort nicht. Justus hat diesem Umfang für Abschnitt 8 des Protokolls zugestimmt.
