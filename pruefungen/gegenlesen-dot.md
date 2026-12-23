# Gegenlesen der Palomar-Fassung durch ChatGPT (Dot)

Dieser Kopf stammt von Claude Opus 5.6, der Sitzung, die die Palomar-Texte geschrieben hat. **Der Bericht darunter ist unverändert.**

- **Wer:** ChatGPT (Dot, OpenAI), 23.12.2026. Die Modellversion konnte es nicht verlässlich angeben. Justus hat den Bericht übergeben.
- **Gelesen:** Stand `6432012`: alle acht Aussagen, `Solution.lean`, Texte, Metadaten und ein Teil der Literatur. Lean hat `Challenge`, `Solution` und `SIRS` gebaut und die Axiome aller acht Sätze ausgegeben: nur die drei üblichen.
- **Nicht geleistet:** Der Vergleich (`lake comparator`) brach dort vor dem Vergleichen ab. Die Beweise wurden nicht vollständig nachvollzogen. `pruefungen/` wurde nicht gelesen.
- **Zeilennummern** im Bericht meinen den Stand `6432012`.

| Befund | Nachgeprüft | Folge |
|---|---|---|
| K1, K3, K4, K7, K9 | kein Fehler gemeldet | keine |
| K2, nichtnegative Impf- und Geburtenrate, Steigung 1 | Stimmt, fehlte im Abstract (`Params.Valid`) | ergänzt |
| K2, Lipschitz auch im Abstract nennen | Für y ≥ 0 folgt sie aus den übrigen Bedingungen, wie der Bericht selbst zeigt | nicht im Abstract. Steht im EXPLAINER und bei `IsSaturating` |
| K5, „nothing is asked of the rates“ | Stimmt, missverständlich | EXPLAINER berichtigt |
| K6, Grundannahmen der Stufenmodelle | Stimmt, an `Stages.Params.Valid`, `TwoStage.Params.Valid` und `ImmuneStages.Params.Valid` geprüft | Absatz im EXPLAINER, Kern im Abstract |
| K8, „Three can“ | Stimmt, zu stark. Lean zeigt nur Instabilität | EXPLAINER berichtigt |
| K10, Luo u. a. 2021 hat andere Gleichungen | **Nicht prüfbar**, wir kennen nur den Abstract | als Angabe dieser Gegenlese genannt. „In whole or in part“ bleibt, weil wir die Voraussetzungen nicht kennen |
| K11, Lahrouz u. a. 2012 impft Neugeborene | **Nicht prüfbar**, eine Websuche ergab keine Gleichungen | „probably contains“ gestrichen, Angabe als solche dieser Gegenlese genannt |
| K12, Bedingungen bei Tang, Teng, Jiang 2015 | Stimmt nach `literatur/2026-12-22_tang-teng-jiang.md` (Corollary 2 und Bedingung (6)) | in Metadaten und EXPLAINER ergänzt |
| K13, absichtlich ungültige Kontrolldateien | Stimmt | Satz in `status` der Metadaten. Die Dateien bleiben |
| K14, keine unabhängige menschliche Prüfung | steht schon so da | keine |

---

# Unabhängige Einreichungsprüfung: SIRS bei Commit 6432012

**Geprüfter Stand:** [Justus42/sirs-global-stability, 6432012d86ea7428a4aa1321c9043764e6b6befb](https://github.com/Justus42/sirs-global-stability/tree/6432012d86ea7428a4aa1321c9043764e6b6befb), PR #93, 23.12.2026. Nur lesend, keine Änderung am Repository. Der Inhalt von `pruefungen/` wurde nicht gelesen. Die folgenden Zeilennummern beziehen sich ausschließlich auf diesen Commit.

## Urteil vorweg

| Prüfpunkt | Ergebnis | Schwere |
|---|---|---|
| Acht formale Aussagen | Sachlich stimmen die Aussagen mit den zentralen Textbehauptungen überein. Alle acht sind echte mathematische Aussagen; keine ergebnisentwertende versteckte Annahme gefunden. | Kein festgestellter mathematischer Blocker |
| Voraussetzungen | Zwei Zusammenfassungen könnten genauer sein: Lipschitz-Fortsetzung und Nichtnegativität der Raten, sowie volle Voraussetzungen der Infektionsstufen. | Niedrig bis mittel |
| Drei Immunitätsstufen | Wirkliche Instabilität eines konkreten inneren Gleichgewichts, nicht Nachweis periodischer Lösungen. Unabhängige exakte Rechnung bestätigt das Beispiel. | Sprachliche Präzisierung empfohlen |
| Literatur | Gatti–Como und mehrere ältere Arbeiten bestätigen die Einordnung. Zwei Literaturverweise lassen sich wesentlich besser abgrenzen (Luo 2021 und Lahrouz 2012). Keine vollständige Vorwegnahme gefunden; keine Neuheitsgarantie. | Mittel |
| Palomar | Die gewählte Konfiguration ist sinnvoll. Challenge liegt unter den harten Grenzen, aber über der empfohlenen Größe. Negativkontrollen sind klar getrennt, könnten bei automatisierter Begutachtung dennoch Erklärungsbedarf auslösen. | Warnung, kein festgestellter Regelverstoß |
| Build | Erfolgreich: Challenge + Solution sowie die gesamte SIRS-Bibliothek mit Lean 4.37.1; alle acht Axiomausgaben nur Standardaxiome. Lokaler Comparator scheitert vor dem Vergleich an der Sandbox. | Kein Build-Fehler; Registry-Vergleich weiterhin erforderlich |

**Meine Empfehlung:** Ich würde nach den kleinen Textkorrekturen K6, K8, K10 und K11 einreichen. Einen mathematischen oder Build-bedingten Grund, den Commit zurückzuziehen, habe ich nicht gefunden. Die Arbeit ist für Fachleute der mathematischen Epidemiologie und nichtlinearer Dynamik relevant, insbesondere die globale Attraktion bei (R₀>1) im heterogenen gerichteten Netzwerk. Ich sehe keinen Grund, sie wegen fehlender Neuheitsgewissheit grundsätzlich nicht als Formalisierung einzureichen. Eine Registrierung ist allerdings weder ein Peer Review noch eine verbindliche Feststellung der Priorität.

Schweregrade hier: **hoch** = mathematische oder mechanische Blockade; **mittel** = relevante mögliche Fehlinterpretation, Literatur- oder Einreichungsrisiko; **niedrig** = Präzisierung, keine Änderung des Satzes. „Geprüft“ heißt in diesem Bericht gelesen bzw. selbst nachgerechnet, nicht pauschal vollständig neu bewiesen.

## 1. Was die acht Aussagen exakt sagen

### Gemeinsames Vokabular (Challenge.lean, Z. 93–153)

- Eine Lösung ist eine Funktion (u: ℝ → E) mit Ableitung (u'(t)=F(u(t))) für alle (t≥0), bei Null rechtsseitig. Die Werte für negative Zeiten sind irrelevant (Z. 99–101). Der Zustand ist ein endlichdimensionaler reeller Vektorraum; die tatsächlich gespeicherten Komponenten bestimmen die Norm.
- Stabilität im Sinne von Lyapunov (Z. 103–108): Zu jedem Fehlerabstand ε>0 gibt es eine Starttoleranz η>0, so dass **jede Lösung mit zulässigem Anfangszustand** und Abstand <η für alle nichtnegativen Zeiten Abstand <ε zum Gleichgewicht hat. Das ist keine Aussage über Störungen der Parameter oder erzwungene externe Einflüsse.
- `ThresholdLaw` (Z. 119–130) ist die Konjunktion folgender drei Aussagen, nicht bloß eine Definition, die die Schlussfolgerung schon voraussetzt:
  1. Für jeden zulässigen Anfangszustand existiert eine globale Lösung, bleibt zulässig, und jede andere Lösung desselben Anfangswerts stimmt für alle (t≥0) mit ihr überein.
  2. Bei (R₀≤1) gibt es kein zulässiges Gleichgewicht mit Infektion, die krankheitsfreie Lage ist stabil, und sämtliche zulässigen Lösungen konvergieren zu ihr.
  3. Bei (R₀>1) ist die krankheitsfreie Lage instabil. Nichtinfektiöse Anfangszustände im jeweils definierten Sinn konvergieren zu ihr. Es gibt genau ein zulässiges Gleichgewicht mit Infektion, dieses ist stabil, und alle von einem infektiösen Anfangszustand ausgehenden Lösungen konvergieren zu diesem Gleichgewicht.
- `G(q_0,q)=q-q_0-q₀ log(q/q₀)` (Z. 140) und `StrictLyapunov` (Z. 148–151) bedeuten: (V(e)=0), (V(s)>0) für **jeden anderen** Zustand in der angegebenen positiven Menge; jede Lösung mit zulässigem infektiösem Start liegt ab jeder Zeit (t>0) in dieser Menge, und ihre zeitliche V-Ableitung ist außerhalb des Gleichgewichts strikt negativ. Keine Voraussetzung, dass V bereits eine Lyapunov-Funktion wäre.
- In den Modellen ohne demographischen Größenwechsel sind alle gespeicherten Anteile nichtnegativ und ihre Summe inklusive des rekonstruierten S-Anteils ist 1. Bei der Hauptvariante sind es nichtnegative Anzahlen relativ zur Referenzgröße, ohne Obergrenze für offene Städte.

Ich verwende J für die Rate der Neuinfektionen. Alle folgenden Netzwerke sind endlich; die Koeffizienten sind zeitunabhängige reelle Zahlen, keine Zufallsgrößen.

### 1. `SIRS.threshold` (Challenge Z. 266–270)

**Voraussetzungen:** beliebiges (n∈ℕ), darunter der triviale Fall 0. Für Stadt i positive Genesungsrate γ_i und Immunitätsverlustrate δ_i. Impfungsrate ν_i und Geburten-/S-Sterberate μS_i nichtnegativ. Die Sterberaten μI_i,μR_i sind jeweils mindestens μS_i. Falls ν_i>γ_i, gilt zusätzlich μR_i≤μI_i. Wenn μS_i=0, dann auch μI_i=μR_i=0. Die Matrix W ist nichtnegativ und ihr gerichteter Graph der positiven Kanten stark zusammenhängend, einschließlich positiver Pfadlänge für i=i (bei n=1 also W_11>0).

Jede Kurve g_ij: R→R ist lokal Lipschitz auf ganz R, erfüllt g_ij(0)=0, wächst monoton (nicht notwendig strikt) auf [0,∞), hat auf (0,∞) monoton nichtsteigenden Quotienten g_ij(y)/y und dessen rechtsseitigen Grenzwert 1 bei 0. Das gilt auch für Kanten mit W_ij=0. (Z. 186–207.)

**Modell** (Z. 228–260): J_i=x_i Σ_j W_ij g_ij(y_j). Es gilt
```
x_i' = μS_i(1−x_i) − ν_i x_i + δ_i z_i − J_i
y_i' = J_i − (γ_i+μI_i)y_i
z_i' = γ_i y_i + ν_i x_i − (δ_i+μR_i)z_i.
```
Zulässig ist x,y,z≥0 sowie x_i+y_i+z_i=1 in jeder Stadt ohne Geburten. Infektion bedeutet mindestens ein y_i>0. Das krankheitsfreie x⁰ ist bei μS=0 gleich δ/(δ+ν), sonst gleich μS(δ+μR)/[μS(δ+μR)+ν μR]; y⁰=0, z⁰=ν x⁰/(δ+μR).
R₀ ist der Spektralradius von K_ij=x⁰_i W_ij/(γ_j+μI_j).

**Behauptung:** die vollständige oben ausgeschriebene ThresholdLaw, insbesondere globale Konvergenz für beliebige zulässige Starts, einschließlich solcher mit einzelnen Nullkomponenten. Nicht lediglich lokale Stabilität. Kein zusätzliches Symmetrie-, Homogenitäts- oder Kleinheitskriterium. `Solution.lean` Z. 68–70 verwendet `Unified.thresholdTheorem`.

### 2. `SIRS.lyapunov` (Challenge Z. 272–284)

**Voraussetzungen:** genau die Modellannahmen aus Satz 1, und zusätzlich ein gegebenes zulässiges Gleichgewicht e=(x*,y*,z*) mit mindestens einem infizierten Eintrag und F(e)=0. R₀>1 steht **nicht** als zusätzlicher Parameter in der Signatur: Das folgt aus Existenz eines solchen Gleichgewichts und Satz 1. Nicht behauptet wird, dass ein solches e für R₀≤1 existiere.

**Behauptung:** Es gibt vier pro Stadt strikt positive reelle Gewichte c_i,t_i,w_i,κ_i, unabhängig von Zeit und Lösung, so dass
```
p_i = x_i + y_i + t_i z_i
V(s) = Σ_i c_i [G(x*_i,x_i)+G(y*_i,y_i)+w_i G(p*_i,p_i)+κ_i G(z*_i,z_i)].
```
Diese konkrete Form erfüllt StrictLyapunov für das gegebene e. Positive Menge: alle x_i,y_i,z_i>0. Die positive Definitheit gilt sogar auf allen strikt positiven Tripeln, unabhängig von der Normierung geschlossener Städte; strikter Abfall wird entlang zulässiger Lösungen mit infektiösem Start verlangt. `Solution.lean` Z. 72–121 konstruiert Gewichte mit Balance und lokalen Gewichtslemmata; die Zulässigkeit der Trajektorie folgt dort aus dem Schwellenhauptsatz.

### 3. `SIRS.threshold_basic` (Challenge Z. 286–374)

**Voraussetzungen:** jede endliche Stadtzahl, nichtnegative irreduzible W wie oben (n=1: W_11>0), γ_i>0 und δ_i>0. Keine Geburten, Todesfälle oder Impfungen; linearer Einfluss der Infizierten g(y)=y. In jeder Stadt x=1−y−z, alle Anteile nichtnegativ. Infektion: mindestens ein y_i>0.
J_i=x_iΣ_j W_ij y_j; y_i'=J_i−γ_i y_i, z_i'=γ_i y_i−δ_i z_i. Krankheitsfrei y=z=0, x=1. R₀=ρ(diag(γ)⁻¹W). Die volle ThresholdLaw wird behauptet. Das ist das Modell von Gatti und Como; insbesondere wird dessen Vermutung über den gesamten Attraktionsbereich bei R₀>1 abgedeckt. `Solution.lean` Z. 123–126.

### 4. `SIRS.lyapunov_basic` (Challenge Z. 376–385)

**Voraussetzungen:** wie 3 und ein gegebenes zulässiges Gleichgewicht e mit Infektion, F(e)=0. **Behauptung:** Es existieren positive c_i, so dass die Funktion
```
V(s)=Σ_i c_i [G(x*_i,x_i)+G(y*_i,y_i)+y*_i G(z*_i,z_i)]
```
die StrictLyapunov-Eigenschaft für e besitzt. Insbesondere ist der relative Gewichtsfaktor des Immunkompartiments explizit y*_i und nicht eine weitere zu findende freie Funktion. Positive Menge und derivative Aussage wie in Satz 2. `Solution.lean` Z. 128–149 reduziert auf eine demographische Konstruktion mit Geburtenrate null.

### 5. `SIRS.threshold_stages` (Challenge Z. 387–525)

**Voraussetzungen:** n endlich; pro Stadt eine endliche, möglicherweise unterschiedlich große Menge von m_i Infektionsstadien. Für jede Stadt b_iq≥0 mit Σ_q b_iq=1 (daher tatsächlich m_i≥1, wenn es diese Stadt gibt). W_ijq≥0 und T_ipq≥0. T kodiert beliebige Übergänge einschließlich Verzweigung und Rückkehr. Pro Stadt dieselbe strikt positive Genesungsrate r_i für **alle** Infektionsstadien, δ_i>0, μ_i≥0, gleiche Geburten- und Sterberaten in allen Kompartimenten. Kein Impfen, keine Sättigung, keine zusätzliche krankheitsbedingte Sterblichkeit. Die **Next-Generation-Matrix zwischen Städten**, nicht die Matrix aller Stadiumsübergänge, ist nichtnegativ irreduzibel. Z. 483–495; eine Irreduzibilität der Übergänge T ist gerade nicht verlangt.

x=1−Σ_q I_iq−z_i; alle Anteile nichtnegativ. J_i=x_iΣ_jq W_ijq I_jq. Es gilt I'_iq=b_iq J_i+Σ_p T_ipq I_ip−(r_i+μ_i+Σ_p T_iqp) I_iq; z_i'=r_iΣ_q I_iq−(δ_i+μ_i)z_i. Krankheitsfrei I=z=0.

Die erwartete Gesamtzeitmatrix eines neuen Infizierten ist [diag(outRate_i)−T_i]⁻¹. Die Reproduktion wird aus den Aufenthaltszeiten, W und Verteilungsgewichten b berechnet (Z. 447–475). Infektion bedeutet mindestens eine besetzte Stufe, von der aus **irgendwo noch Neuinfektionen verursacht werden können** (direkt oder nach Übergängen), Z. 477–481. Besetzung einer nicht mehr übertragungsfähigen Stufe genügt nicht. Behauptung: volle ThresholdLaw mit exakt dieser Infektionsmenge; ausdrücklich auch Konvergenz zur krankheitsfreien Lage bei solchen nichtübertragungsfähigen Starts im überkritischen Fall. `Solution.lean` Z. 151–153.

### 6. `SIRS.threshold_two_stages` (Challenge Z. 527–657)

**Voraussetzungen:** endliche Stadtzahl, zwei Infektionsstadien a und y aufeinanderfolgend, Übergangsrate α_i>0, direkte Genesung aus a mit 0≤κ_i≤γ_i, Genesung aus y mit γ_i>0, Immunitätsverlust δ_i>0, gleiche natürliche Geburten- und Sterberate μ_i≥0. Beide Kontaktmatrizen WA,WI nichtnegativ. Irreduzibilität der kombinierten Next-Generation-Matrix, nicht jeder einzelnen Kontaktmatrix. Jede Neuinfektion beginnt in a; kein Rückweg y→a. Die vier Anteile x=1−a−y−z,a,y,z sind nichtnegativ. J_i=x_iΣ_j(WA_ij a_j+WI_ij y_j).
a'=J−(α+κ+μ)a, y'=αa−(γ+μ)y, z'=κa+γy−(δ+μ)z.
R₀=ρ(K) mit K_ij=WA_ij/(α_j+κ_j+μ_j)+WI_ij α_j/[(α_j+κ_j+μ_j)(γ_j+μ_j)]. Ein Start zählt als infektiös, wenn a in mindestens einer Stadt positiv ist oder y in mindestens einer Stadt positiv ist, deren zweite Stufe irgendwo eine positive Übertragungsrate hat. Krankheitsfrei a=y=z=0. Behauptung: volle ThresholdLaw. Sonderfall Latenz: WA=0, κ=0. `Solution.lean` Z. 155–157.

### 7. `SIRS.threshold_immune_stages` (Challenge Z. 659–755)

**Voraussetzungen:** alle Stadtzahlen, W nichtnegativ irreduzibel, γ_i,δ₁_i,δ₂_i>0, alle Stadtparameter dürfen verschieden sein. Kein Impfen, keine Geburten, Todesfälle oder Sättigung. x=1−y−z₁−z₂, alle vier nichtnegativ. J=x_iΣ_j W_ij y_j; y'=J−γy, z₁'=γy−δ₁z₁, z₂'=δ₁z₁−δ₂z₂; daher x'=δ₂z₂−J. R₀=ρ(W diag(γ)⁻¹); Infektion mindestens ein y_i>0; krankheitsfrei y=z₁=z₂=0.

**Behauptung:** volle ThresholdLaw. Die zwei Immunitätsstufen haben beliebige positive, auch unterschiedliche Raten. Keine Aussage über beliebige Immunitätsverteilungen. `Solution.lean` Z. 159–162.

### 8. `SIRS.three_stages_unstable` (Challenge Z. 757–821)

**Voraussetzungen:** keine übergebenen Variablen und keine Hypothesen; ein festes Ein-Stadt-Modell mit β=152, γ=133 und allen drei Immunitätsverlustraten δ₁=δ₂=δ₃=1; keine Demographie, keine Impfung, lineare Infektion, der Gesamtanteil ist 1. Zulässige Zustände sind nichtnegative y,z₁,z₂,z₃ und x=1−y−z₁−z₂−z₃≥0. J=βxy, y'=J−γy; die übrigen drei Gleichungen sind die serielle Immunitätskette, beginnend mit γy.

**Behauptung:** R₀>1 und es gibt ein zulässiges infiziertes Gleichgewicht e. Es ist sogar das einzige Gleichgewicht mit y≠0 im gesamten gespeicherten reellen Zustandsraum (Z. 818–819 verlangen kein `admissible` für e'), und es ist gegenüber zulässigen Anfangszuständen nicht Lyapunov-stabil. Damit gilt ThresholdLaw für dieses Modell nicht. Kein Satz über Limitzyklen, kein quantifizierter Mindestabstand, keine vollständige Klassifikation dreistufiger Modelle. `Solution.lean` Z. 164–174 benutzt die expliziten Gleichgewichts- und Instabilitätslemmata.

## 2. Semantisches Audit und konkrete Befunde

### K1 – Kein Zirkelschluss / keine erschlichene Definition (geprüft, kein Fehler)

**Datei:** Challenge.lean Z. 99–151, 186–207, 228–260, 447–495, 599–622; Solution.lean Z. 68–174; comparator.json Z. 4–19.

Die Hypothesendatensätze der fünf Modelle enthalten nur Modellparameterbedingungen, keine Konvergenz, Existenz eines Gleichgewichts, Stabilität oder Lyapunov-Bedingung. Die letzten beiden Funktionen sind **Definitionen des zu zeigenden Prädikats**, nicht Annahmen im Hypothesenblock. Es handelt sich nicht um ein künstlich definiertes R₀, das den Ausgang der Dynamik hineincodiert. Ich habe alle acht Theorem-Köpfe in Challenge und Solution zusätzlich mit einem Textvergleich geprüft: alle acht identisch; alle acht stehen in comparator.json und im YAML-Alignment. Die gemeinsame ThresholdLaw-Definition stimmt auch wörtlich mit `SIRS/Demography/Statement.lean` Z. 37–66 überein. Das ist ein statischer Befund, keine Ersatzprüfung für Comparator.

Die Voraussetzungen sind nicht widersprüchlich. Einfache konkrete Kontrollen: n=1, W=2, γ=δ=1, übrige Raten null, g(y)=y liefert R₀=2, e=(1/2,1/4,1/4); W=1/2 liefert R₀<1. Im Mehrstufenmodell genügt eine Infektionsstufe, b=1,T=0 und dieselben Raten. Zweistufenmodell: WA=0, WI=4, α=γ=δ=1, κ=μ=0 liefert R₀=4 und x=a=y=z=1/4. Bei zwei Immunitätsstufen mit allen Übergangs- und Genesungsraten 1 und W=2 erhält man x=1/2, y=z₁=z₂=1/6. Alle sind zulässige, nichtleere Beispiele (unabhängig durch Substitution geprüft). Die Wahl n=0 erzeugt nur einen ausdrücklich erwähnten trivialen Randfall, nicht einen Trick im allgemeinen Satz.

### K2 – Hauptmodell und Regularität (geprüft; niedrig, Textpräzisierung)

**Datei:** Challenge.lean Z. 26–30 gegenüber 186–207; formalization.yaml Z. 19–23; EXPLAINER.md Z. 56–68.

Der Kurztext in Challenge und der Abstract im YAML lassen die lokale Lipschitz-Stetigkeit auf R und die Festlegung des Grenzwerts exakt auf 1 zum Teil weg bzw. umschreiben ihn. Der ausführliche Explainer nennt beides ausdrücklich. Die Lücke ist nicht materiell für die nichtnegativen epidemiologischen Zustände: aus 0≤a<b, a>0, Monotonie und g(b)/b≤g(a)/a≤1 folgt 0≤g(b)−g(a)≤b−a; ebenso bei a=0. Die Kurve ist auf [0,∞) also sogar 1-Lipschitz. Sie kann lokal Lipschitz auf R fortgesetzt werden, etwa mit Null auf der negativen Halbachse. Bei beliebiger positiver endlicher Anfangssteigung k normalisiert man g/k und ersetzt W durch kW, ohne die Gleichungen zu ändern. Trotzdem ist die wörtliche Lean-Annahme stärker als die bloße Kurzfassung. Vorschlag YAML nach Z. 23: “The curves are normalised to unit right derivative and locally Lipschitz extended to the real line.” Nicht als neue biologische Einschränkung darstellen.

In Z. 20 des YAML stehen Rückgewinnungs- und Immunitätsverlustraten >0, aber die Nichtnegativität von ν und μS ist nicht ausdrücklich genannt. EXPLAINER Z. 60 sagt “may be zero”, Challenge Z. 27 sagt ≥0. Für eine eigenständig verständliche Kurzfassung auch “vaccination and birth rates are nonnegative” ergänzen.

### K3 – R₀ und krankheitsfreies Gleichgewicht (geprüft, kein Fehler)

**Datei:** Challenge.lean Z. 233–260, 345–348, 460–475, 599–601, 722–744; EXPLAINER Z. 51–54.

Für das Hauptmodell löst y=0, z=νx/(δ+μR) die Gleichungen genau mit dem angegebenen x⁰; wenn μS=0 ist wegen der zusätzlichen Normierung x⁰=δ/(δ+ν). Nenner sind unter Valid strikt positiv. Für das Grundmodell stimmen Zeilen- und Spaltennormalisierung des R₀ im Spektralradius überein: D⁻¹W und WD⁻¹ sind über D=diagγ ähnlich. In der Mehrstufenform ist diag(outRate)−T wegen r_i+μ_i>0 strikt zeilendiagonaldominant und daher invertierbar; die totalisierte Lean-Matrixinverse macht die Definition nicht leer. In der Zweistufenform stimmen erwartete Aufenthaltsdauer und Folgegenerationenmatrix genau mit dem Modell überein.

Die vereinfachte Beschriftung „largest eigenvalue“ ist für die nichtnegative Matrix dank Perron-Frobenius zutreffend (größter Betrag liefert positiven reellen Perron-Eigenwert), nicht für beliebige Matrizen. Die berechnete Größe kann bei Impfung als Kontrollreproduktionszahl bezeichnet werden; der Explainer weist korrekt darauf hin.

### K4 – Schwellenprädikat und mathematische Stabilität (geprüft, kein Fehler; niedrige Präzisierung)

**Datei:** Challenge.lean Z. 99–130; EXPLAINER.md Z. 72–82; YAML Z. 15–17.

Die Definition beschränkt die Stabilität auf zulässige Startwerte, wie im Fach üblich. Sie setzt nicht voraus, dass Lösungen bereits konvergieren oder existieren: Existenz wird in derselben Konjunktion bewiesen. Gleichheit von Lösungen nur auf t≥0 ist korrekt. Der Prädikatsname ThresholdLaw ist hier stärker als ein bloßes Vorzeichenkriterium.

Allgemein fordert das Prädikat nicht explizit `free ∈ Adm ∧ F free = 0`. Bei den konkreten Definitionen folgt dies aber unmittelbar aus den Gleichungen (K3; bei den anderen Modellen ist die gespeicherte Null ein offensichtliches Gleichgewicht). Somit keine Wechselwirkung mit der freien Parametrisierung des Prädikats, die den Hauptsatz abschwächt. „Der einzige krankheitsfreie Zustand“ wäre als Aussage über alle Zustände mit y=0 zu stark; „einziges krankheitsfreies Gleichgewicht“ ist korrekt. EXPLAINER verwendet überwiegend diese Bedeutung.

### K5 – Irreduzibilität und scheinbar positive Verbindung (geprüft; niedrig)

**Datei:** Challenge.lean Z. 195, 303–310; EXPLAINER.md Z. 58–59 und 80–82.

Die genaue Mathlib-Definition im gepinnten Mathlib, `Mathlib/LinearAlgebra/Matrix/Irreducible/Defs.lean` Z. 78–88, enthält Nichtnegativität und starke Verbindung mit positiv langen Pfaden. Bei zwei verschiedenen Städten ist null auf einzelnen W-Einträgen, auch auf der Diagonalen, gestattet; Symmetrie ist nicht verlangt. Bei n=1 muss W_11>0 sein. EXPLAINER Z. 81–82 („nothing is asked of the rates except that they are positive“) klingt isoliert so, als müssten alle W-Einträge positiv sein oder als entfiele Irreduzibilität. Voraussetzung 1 bleibt aber ausdrücklich bestehen. Vorschlag: “The contact matrix is still nonnegative and irreducible; recovery and waning rates need only be positive.” Für Gatti–Como wird der mögliche Ein-Stadt-Sonderfall W=0, falls deren Konvention ihn erlaubt, in YAML Z. 66–67 bereits ehrlich abgegrenzt.

### K6 – Stufenmodelle im Kurztext (geprüft; mittel)

**Datei:** EXPLAINER.md Z. 84–98, YAML Z. 31–35, Challenge.lean Z. 483–495, 603–622, 678–684.

Der Explainer nennt die wesentlichen zusätzlichen Einschränkungen (gleiche Genesungsrate bei beliebig vielen Infektionsstufen; κ≤γ bei zwei Stufen; nur zwei Immunitätsstufen ohne Demographie) und die richtige spezielle Infektionsmenge. Er sollte zusätzlich in einem Satz die **vollständigen** Grundannahmen dieser Modelle angeben, insbesondere nichtnegative Kontakt-/Übergangsraten, normierte Eintrittsanteile b, gleiche natürliche Sterberaten und Geburtenraten sowie starke Verbindung der Next-Generation-Matrix. Bei zwei Stufen ist α>0 und nicht bloß α≥0 zwingend. Insbesondere sind „any number of stages“ und „any rates“ keine Aussage über Modelle mit völlig getrennten Städten oder beliebig wechselnden Genesungsraten.
Gute Ergänzung: “For both infection-stage models, the next-generation matrix is nonnegative and irreducible; all transition rates are nonnegative, the loss-of-immunity rate is positive, natural birth and death rates coincide, and in the two-stage case the forward transition rate is positive.” Für das beliebige Stadienmodell noch b-Summe 1 explizit nennen. Kein Lean-Umbau erforderlich.

### K7 – Lyapunov-Funktion und Textformel (geprüft, kein festgestellter Fehler)

**Datei:** Challenge.lean Z. 140–151, 276–284 und 378–385; Solution.lean Z. 72–121, 128–149; EXPLAINER.md Z. 122–169.

V ist weder eine beliebige nur definitorisch absteigende Funktion noch wird die Positivität von e vorausgesetzt, außer dass es ein zulässiges infiziertes Gleichgewicht ist. In der Lösung wird die komponentenweise Positivität von e abgeleitet (Z. 80) und die Gewichte werden tatsächlich gewonnen. Der Positivitätsbereich ist deutlich. Lean's Real.log ist bei Null totalisiert; insbesondere folgt nicht V(0)=∞ als formaler Wert. Der Text behauptet nur das Wachstum beim Annähern von positiven Werten her und schließt Randpunkte ausdrücklich aus. Also kein Definitionsschwindel.

Die eigens nachgerechnete Grundmodellformel aus EXPLAINER Z. 152–155 stimmt in einem Ein-Stadt-Test (γ=δ=1, W=2, e=(1/2,1/4,1/4), Zustand (3/10,3/10,4/10)): beide Seiten −0,176041666666667. Zudem stimmt die allgemeine Struktur: bei b_ij=c_i x_i* W_ij y_j* ist Zeilen-/Spaltenbalance die Voraussetzung für das Wegfallen der logarithmischen Netzterme; die verbleibenden Summanden beruhen auf x+y+z=1. Dieser Test prüft **nicht** den vollständigen Beweis der städtischen Ungleichung im verallgemeinerten Modell. Die Formen G und die Balancegewichte sind bekannte Techniken, nicht als eigene Erfindung ausgegeben.

### K8 – Instabilität bei drei Immunitätsstufen (geprüft; mittel, Textgrenze)

**Datei:** Challenge.lean Z. 804–821, EXPLAINER.md Z. 100–105 und 251–266, YAML Z. 378–382.

Unabhängige exakte Nachrechnung: x*=133/152=7/8, y*=1/3200, z₁*=z₂*=z₃*=133/3200. Für J der Linearisierung in den vier unabhängigen Variablen (y,z₁,z₂,z₃) ergibt sich

```
J = [−19/400 −19/400 −19/400 −19/400
      133       −1        0        0
        0        1       −1        0
        0        0        1       −1]
χ(λ)=λ⁴+(1219/400)λ³+(473/50)λ²+(4019/200)λ+19.
```

Die exakte zweite Hurwitz-Determinante ist 174687/20000>0; die dritte ist −1882211/2000000<0. Rouths Vorzeichenfolge zeigt zwei Wurzeln mit positivem Realteil. Numerische Gegenprobe: +0,00205682968 ± 2,56688987448i; die anderen zwei −1,52580682968 ± 0,74534485934i. Das Gleichgewicht liegt im Inneren des Simplex, sodass die Instabilität nicht aus unzulässigen Alterationen kommt. Auch Eindeutigkeit unter y≠0 folgt unabhängig: die stationären Gleichungen erzwingen die oben angegebenen Anteile. Der mathematische Beispielbefund ist substantiell und korrekt formuliert.

**Textgrenze:** Aus Instabilität allein folgt noch nicht, dass es eine nichtkonvergente Trajektorie oder eine periodische Lösung gibt. EXPLAINER Z. 100–105 und YAML Z. 382 sagen das schon deutlich. Z. 261 (“two such stages still cannot prevent the settling. Three can”) könnte dagegen als Nachweis von dauerhaftem Schwingen bzw. von Nichtkonvergenz gelesen werden. Empfohlen: “With three stages the endemic equilibrium can already lose Lyapunov stability; persistent oscillations are a separate, previously known phenomenon.” Auch Titel und Einleitung als Frage beibehalten, nicht behaupten, dieses konkrete Lean-Beispiel zeige einen Grenzzyklus.

### K9 – Grenzen der Anwendung (geprüft, kein Fehler)

**Datei:** EXPLAINER.md Z. 251–276, YAML Z. 31–36 und 254–259.

Die Aussagen betreffen autonome deterministische Kompartimentmodelle. Es gibt keinen mathematischen Schluss auf konkrete Infektionen, Interventionswirksamkeit, Ansteckungswahrscheinlichkeiten von Einzelpersonen oder Zeit bis zur Konvergenz. Die Summe bei offenen Städten darf sich ändern; nicht die aktuelle Bevölkerungsgröße steht im Nenner der Kontaktfunktion. Das ist wichtig insbesondere für den Vergleich mit Li et al. Der Explainer schränkt diese Bezüge ausreichend ein. Relative Stabilität und Norm der gespeicherten Anteile sind korrekt, siehe fidelity im YAML Z. 308–315.

## 3. Fremde Arbeiten und Priorität

Die genauen Hauptquellen habe ich an diesem Commit mit den erreichbaren Originalen/Verlagsauszügen verglichen. Eine ältere Arbeit mit gleichem vollständigen Hauptsatz für beliebige stark zusammenhängende gerichtete Netzwerke, alle in Challenge zugelassenen Geburten-/Sterberaten, Impfungen und alle paarweisen Sättigungskurven habe ich dabei nicht gefunden. Das ist **kein Nichtexistenznachweis**. Kein Anspruch auf erste globale Stabilität von SIRS allgemein. Gerade die Abgrenzung der Teilmodelle ist für die Einreichung wichtig.

| Quelle und Bezug im Commit | Selbst zugänglich | Was sie abdeckt / Bewertung |
|---|---|---|
| [Gatti–Como, arXiv:2604.21065v2](https://arxiv.org/html/2604.21065v2), Challenge Z. 57–62, YAML 58–71 | Volltext, Gleichungen (1),(3), Lemma 1, Abschnitt IV-B/V und Anhang G, Proposition 2 | Exakt das Grundmodell; bei R₀>1 lokale Stabilität, globale Attraktion ausdrücklich vermutet nach Satz 3 und bei Simulationen; Rang-eins plus gleiche γ in Prop. 2. Die Beschreibung im Paket stimmt. Kein Nachweis der allgemeinen Vermutung in v2. |
| [Lin–So 1993](https://doi.org/10.1017/S0334270000008900), YAML 106–114, EXPLAINER 25–27, 221–224 | Original-PDF | SIRS mit Geburten, Gleichung (1.1); globale Stabilität als offene Frage (Einleitung, S. 283); Zusatzbedingungen kleiner gemeinschaftsübergreifender Kopplung. Richtige historische Einordnung. |
| [Muroya–Enatsu–Kuniya 2013, Originalmanuskript](https://www.rs.tus.ac.jp/yenatsu/achievement/nonrwa_0613.pdf), YAML 91–97 | Volltext | Satz 1.1: zusätzliche Bedingung (1.9) μS_i S*_i ≥ δ_i R*_i. Bilineares Modell ohne Impfung; erhebliche Überlappung, aber nicht der neue Bereich. |
| [Muroya–Kuniya 2014](https://doi.org/10.1016/j.aml.2014.07.005), YAML 98–104 | Bibliographie/Abstract | Weitere hinreichende Bedingungen. Exakte Grenzen nicht neu geprüft. |
| [Tang–Teng–Jiang 2015](https://doi.org/10.11650/tjm.19.2015.4205), [Originalartikel als PDF](https://scispace.com/pdf/global-behaviors-for-a-class-of-multi-group-sirs-epidemic-58c3mjcnlg.pdf), YAML 139–148, EXPLAINER 230–234 | Volltext, insbesondere Theorem 2, Cor. 2, Remark 3 (S. 1529–1531) | H* zusammen mit (6),(7); selbst im linearen S-Spezialfall Cor. 2 bleibt μS_i S*_i≥δ_i R*_i. Unter den Valid-Annahmen berücksichtigt der neue Satz diesen Rest ohne die zusätzliche Gleichgewichtsungleichung. Nicht die ganze offene Frage nach Entfall von (6) und H* gelöst. |
| [Li et al. 2026](https://link.springer.com/content/pdf/10.1007/s12190-026-02864-2.pdf), YAML 149–158, EXPLAINER 235–238 | Original-PDF, ausgewählte Abschnitte | Infektionsrate mit Gruppengrößen im Nenner; zusätzliche Bedingung d_i S*_i≥ξ_i R*_i bei fehlender krankheitsbedingter Sterblichkeit. Die Einschränkung der Übertragung im YAML ist sinnvoll: kein Schluss für die volle nichtautonome Reduktion / vollständige ursprüngliche Dynamik. |
| [Luo–Zhang–Teng–Zheng 2021](https://www.sciencedirect.com/science/article/abs/pii/S0378475420303955), YAML 159–168, Challenge 74–77, EXPLAINER 226–229 | Abstract **und** längere Verlagsabschnitte einschließlich dargestellter Modellgleichungen, aber kein vollständiger Beweis | Siehe K10 unten. Kein direktes gleiches Modell im zugänglichen Teil. |
| [Ottaviano–Sensi–Sottile 2023](https://arxiv.org/html/2202.02993v2), YAML 236–242 | Volltext | Heterogene SAIRS; §5.2 Theorem 15 setzt gleiche Genesungsrate, (μ_i+ν_i)S*_i≥γR*_i sowie δ>ν_i voraus. Homogenität verschiedener Krankheitsraten in der Arbeit; nicht vollständige Stufen-Sätze des Pakets. |
| [Lahrouz–Omari–Kiouach–Belmaâti 2012](https://www.sciencedirect.com/science/article/pii/S0096300311014834), YAML 222–228, EXPLAINER 213 | Abstract und Modellformulierung des Verlags, nicht der volle Beweis | Siehe K11. Die Impfmechanik ist anders. |
| [d'Onofrio–Manfredi–Salinelli 2019](https://arts.units.it/bitstream/11368/3029110/1/J92%202019%20FEJAM%20%20dOnofrio%20MS117020147.pdf), YAML 179–185, EXPLAINER 246–249 | Original-PDF/ausgewählte Abschnitte | Einzelpopulation, andere demographische Dynamik, Lyapunov-Konstruktionen. Entropie-/Logarithmusmethode als Hintergrund angemessen. |
| [Guo–Li–Shuai 2006](https://sites.ualberta.ca/~myli/research/ps_files/multigp_sir.pdf), YAML 72–77 | Original-PDF | Mehrgruppen-SIR, keine temporäre Immunität; Standardmethode für Netzgewichte. |
| [Hethcote–Stech–van den Driessche 1981](https://epubs.siam.org/doi/abs/10.1137/0140001?journalCode=smjmap), YAML 187–195, Challenge 69–71 | Verlagsabstract, Volltext nicht erneut gelesen | Destabilisierung und nichtlineare Oszillationen durch Verzögerungen. Paket bezeichnet das Phänomen ausdrücklich als bekannt; genaue Grenze drei Stufen aus diesem Original hier nicht unabhängig überprüft. |
| [Stech–Williams 1981](https://doi.org/10.1007/BF00275827), [Thieme–van den Driessche 1999](https://doi.org/10.1090/fic/021/38), YAML 196–211 | Bibliographie und spätere Verweise; Originale hier nicht zugänglich | Die genau zitierten Sätze 5.1/6.1 des letzteren und der historische Beleg für ein/zwei Stufen bleiben in dieser Lesung unbestätigt; kein entgegenstehender Befund. |
| [Muroya–Kuniya–Enatsu 2015](https://www.aimsciences.org/article/doi/10.3934/dcdsb.2015.20.3057), YAML 115–123 | Verlagsabstract | Modell mit Rückfall und Verzögerung, zusätzliche hinreichende Bedingungen. Kein vollständiger Beweis zugänglich. |
| [Fan et al. 2018](https://doi.org/10.1142/S1793524518500067), YAML 124–131 | Abstract-Angabe; Originalvolltext nicht geöffnet | Mehrgruppen-SEIRS mit Impfung auch in stark verbundenem Netz. Mögliche Überschneidung mit Latenz-Sonderfall; genaue Bedingungen offen. |
| [Yang–Draief–Yang 2017](https://doi.org/10.1002/mma.4061), YAML 229–235 | Abstract / Autoren-Repositorium-Metadaten | Netz-SIRS mit hinreichenden Bedingungen; Volltext und genaue Parametergrenzen nicht erreichbar. |
| [Nyamoradi–Allali–Ahmad 2026](https://doi.org/10.22034/cmde.2025.64267.2901), YAML 169–178 | Bibliographie, Volltext hier nicht erhalten | Die Kritik am Beweis und an gedruckten Voraussetzungen im Paket habe ich **nicht unabhängig verifiziert**. |
| Tang–Teng–Abdurahman 2017, DOI [10.1007/s40840-016-0315-5](https://doi.org/10.1007/s40840-016-0315-5), YAML 212–221 | Verlagsseite nicht geöffnet | Corollary 3.1 und genaue Impfgrenze diesmal nicht erneut am Original geprüft; Einordnung als Einzelpopulation aufrecht, aber kein eigenes Urteil über den Satz. |
| Lu–Lu 2017, Röst–Tekeli 2020, Gonçalves et al. 2010 und Vassena et al. 2024 | Nicht einzeln vollständig gegengelesen | Bibliographie im Paket vorhanden; historische Einzelansprüche hier nicht als bestätigt ausgeben. |
| Goh 1977, Guo–Li–Shuai 2008 (YAML 78–90) | Quellenangaben/Einordnung, nicht vollständig erneut geöffnet | Klassische Lyapunov- und graphentheoretische Techniken; keine Exklusivitätsbehauptung. |

### K10 – Luo 2021: wichtiger Vorbehalt kann genauer werden (geprüft, mittel)

**Datei:** Challenge.lean Z. 73–77; formalization.yaml Z. 38–40, 159–168; EXPLAINER.md Z. 226–229.

Ich konnte beim Verlag über den Abstract hinaus den Abschnitt „Global stability for homogeneous space and heterogeneous diffusion model“ mit vier Gleichungen lesen. Für räumlich konstante Lösungen bleiben dort die Kompartimente S,E,I,R (SEIRS), die gesamte Neuinfektion tritt zuerst in E ein, E→I mit endlicher positiver Rate ε, und S wird durch R→S wieder aufgefüllt. Impfungen S→R fehlen in den gezeigten Gleichungen. Die Alters-/Stadienstruktur und Demographie weichen deshalb vom Haupttheorem ab. Es gibt ferner eine Conjecture 1 in der numerischen Diskussion, deren genaue Aussage im zugänglichen Ausschnitt nicht vollständig vorliegt. Der vorhandene Warnsatz ist redlich, aber „in whole“ erscheint nach diesen sichtbar anderen Gleichungen zu pessimistisch. Der Übergang ε→∞ wäre ein singulärer Grenzübergang; globale asymptotische Stabilität in endlichen ε impliziert nicht ohne Zusatzargument die globale Stabilität des Grenzsystems. Der sichtbare Satz erfasst auch nicht automatisch beliebige Impfraten.

**Vorgeschlagene Fassung:** “The publisher's accessible model equations concern a multi-group SEIRS reaction–diffusion system with a latent compartment, not the general vaccinated SIRS system stated here. The full stability hypotheses were unavailable; overlap with the latency case or related limiting models remains to be determined. We make no claim of novelty.” Das lässt die Möglichkeit älterer Teilresultate offen, nennt aber den überprüften Unterschied. Insbesondere bitte nicht schreiben, die Arbeit behandle sicher den vollständigen SIRS-Theoremparameterbereich.

### K11 – Lahrouz 2012: Impfmodell ist anderes (geprüft, mittel)

**Datei:** formalization.yaml Z. 222–228 und EXPLAINER.md Z. 213.

Der zugängliche Verlagsabschnitt „Model formulation and equilibria“ gibt eine Geburtenrate b an, von der ein Anteil p geimpft in die Population eintritt; der restliche Anteil ist empfänglich. Das sind Impfungen bei Eintritt (Immune erhalten pb), nicht fortlaufende Impfungen empfänglicher Personen mit Fluss νS. Die natürliche Sterberate ist dort einheitlich, mit einer zusätzlichen Infektionssterberate; es sind nicht drei beliebige Sterberaten. Also ist „probably contains SIRS.threshold for one city“ zu stark. Es gibt Überschneidungen, insbesondere p=0, ν=0 und passende Sterberaten, aber keine direkte Identifikation der allgemeinen ODEs. **Ändern:** “Related one-population result with vaccination at recruitment, rather than a vaccination flow proportional to susceptible population; complete comparison not available.” 

### K12 – Exakte Abgrenzung Tang et al. (geprüft; niedrig)

**Datei:** YAML Z. 145–148, EXPLAINER.md Z. 230–234.

Der Hauptsatz beseitigt bei linearer Suszeptiblen-Abhängigkeit insbesondere die Gleichgewichtsbedingung in Cor. 2. Der YAML-Notiz fehlt an dieser Stelle der explizite Verweis auf die eigenen Mortalitäts- und Sättigungsannahmen, die der Explainer nennt. Tang et al. formulieren auch die stärkere Frage nach Entfernung ihrer Bedingung (6), welche der neue Satz gerade nicht generell beantwortet. Am besten beide Bedingungen konkret nennen, damit die Einreichung nicht als Lösung des vollständig allgemeinen Tang-Problems missverstanden wird.

### Was sonst gesucht wurde

Gezielt neu gesucht nach Netzwerk-SIRS globaler Stabilität, mehrgruppigen SIRS/SEIRS- und SAIRS-Modellen mit beliebigen Übergängen, Impfung, heterogenem Kontakt und nach 2025/2026er Arbeiten. [Feng–Teng–Zhang 2015](https://www.aimspress.com/fileOther/PDF/MBE/1551-0018_2015_1_99.pdf) behandelt Latenz und Rückfälle; es ist wegen anderer Kompartimentübergänge nicht unmittelbar der Hauptsatz. [Global stability of epidemic models with uniform susceptibility, arXiv:2512.11003](https://arxiv.org/abs/2512.11003) setzt in der Abstractbeschreibung voraus, dass Individuen nur einmal infiziert werden können; das trifft SIRS nicht. Keine neue eindeutige Vorwegnahme gefunden. Zur Priorität der beliebig vielen Infektionsstadien und der zwei Immunitätsstadien im Mehrgruppensystem bleibt eine spezifische Literaturprüfung sinnvoll. Die stärkste sicher einzuordnende neue Behauptung gegenüber dem konkreten benannten Vorläufer ist das Schließen der Attraktionsvermutung von Gatti–Como innerhalb ihrer Modellannahmen.

## 4. Palomar-Regeln und Paketqualität

Verglichen mit den öffentlich zugänglichen, aktuellen [Einreichungshinweisen](https://palomar-registry.org/how-to-submit) und dem verlinkten [Submission Standard, CONTRIBUTING.md](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md), insbesondere §§1, 2.1–2.5, 3.1–3.2. Diese Regeln können sich ändern; es handelt sich nicht um ein Urteil der Registry.

| Regelbereich | Feststellung am Commit | Bewertung |
|---|---|---|
| Exakter öffentlicher SHA | Git hat exakt den angeforderten Commit geliefert. | OK |
| Projektpfad | Projekt liegt unter `lean/`; Toolchain, Lakefile, Manifest, Challenge, Solution, Comparator und Metadata vorhanden. Einreichungsfeld Project path = `lean`; konventionelle Konfigurationspfade innerhalb dieses Projekts. | OK |
| Größe | GitHub-Tree-Metadaten sind nicht abgeschnitten; Summe der Blob-Größen 4.540.966 Byte, deutlich unter 500 MiB. `Challenge.lean`: 823 Zeilen / 37.843 Byte. `Solution.lean`: 176 / 8.822. | Harte Grenzen eingehalten. Challenge deutlich über bevorzugten 300 Zeilen / 32 KiB: Warnung, nicht automatische Ablehnung. |
| Modul-/Zeilengrenzen | 109 Lean-Dateien im zugänglichen Lean-/Palomar-Bereich, alle mit `module` am Anfang und höchstens 823 Zeilen. Git-Tree enthält außerhalb des ausgeschlossenen Ordners keine weiteren Lean-Dateien; dort lagen keine Lean-Dateinamen vor (nur Tree-Metadaten). Keine Gitlinks oder Symlinks und keine auffälligen kompilierten Artefaktsuffixe im Git-Tree. | OK im statischen Scan |
| Dependencies | lean-toolchain: leanprover/lean4:v4.37.1; Mathlib-Revisionshash 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf, dessen lean-toolchain ebenfalls v4.37.1. Manifest vorhanden, gepinnte Git-Revisionsangaben. Challenge importiert nur Mathlib (Z. 3). | OK; Palomar prüft tatsächliche Auflösung |
| Comparator | comparator.json Z. 4–19 listet sämtliche 8 Theoreme, definition_names leer (keine unbestimmte Definition), exakt die drei Standardaxiome. Alle 8 Theorem-Köpfe entsprechen sich statisch. | OK auf Dateiebene; tatsächlicher Vergleich gesondert |
| Lizenz | Root LICENSE ist Apache 2.0; YAML Z. 46 Apache-2.0, kein zweiter konventioneller Lizenzdateiname im Tree. | OK |
| Metadata | YAML v0.4, Titel, Abstract (3.170 Zeichen), menschlicher Autor und verantwortlicher Maintainer, Sachklassifikationen, AI-Methoden und Reviewstatus, 23 Quellen, source-based durch adapts Gatti–Como; YAML parsebar; acht Alignment-Namen stimmen. | Grundstruktur OK; Registry-Validierung nicht ersetzt, insbesondere ORCID-Record nicht geprüft |
| Forschungsinteresse | Konkreter fachlicher Bezug, verifizierbares Bündel echter nichttrivialer Aussagen, gezielte Literaturabgrenzung statt einer ungeprüften Behauptung völliger Neuheit. | In meiner Einschätzung geeignet; kein Rechtsanspruch auf Registrierung |

**K13 – bewusst unzulässige Kontrollbeweise (geprüft; mittel als redaktionelles Risiko, nicht als gefundenes Proof-Loch).** 
Dateien: `lean/lakefile.toml` Z. 1–24, `lean/README.md` Z. 29–32, 54–70; `lean/controls/Controls/CustomAxiom.lean` Z. 9, `KernelBypass.lean` Z. 11–18, `ForgedRecord.lean` Z. 11–17, `lean/controls/scan/RewriteCheck.lean` Z. 4–10. Diese Dateien sind absichtlich ungültige Testfixtures; die Definitionen und Namen sowie README erläutern ihre Funktion. Die Controls-Bibliothek ist kein defaultTarget und wird von den produktiven Dateien nicht importiert. Ich habe nur die produktiven Ziele gebaut bzw. zu bauen versucht, nicht die negativen Kontrollen. Wer nach “sorry”, “axiom” oder Kernel-Bypass im gesamten Repository sucht, wird diese finden. Ein Hinweis im YAML-Status Z. 258–262, dass der Count explizit **auch die bewusst fehlerhaften Kontrollfixtures nicht mitzählt**, wäre hilfreich. Entsprechendes steht im README. Die öffentliche Regel verlangt insbesondere, dass die zu vergleichenden Solution-Deklarationen keine verbotenen Axiome verwenden; aus ihr folgt nicht, dass jede unbenutzte Testfixture ein gültiger Beweis sein muss. Die Registry mag dennoch Rückfragen stellen oder technische Maßnahmen gegen bestimmte Quelldateien anwenden. Keine Behauptung einer sicheren Ablehnung; keine Aufforderung, Tests zu verheimlichen. Saubere Alternative bei Rückfrage: dokumentierte separate Testfixtures als Nicht-Lean-Dateien, die nur für Sicherheitstests in einem temporären Verzeichnis erzeugt werden.

**K14 – Eigenständigkeit der Build-Aussage (geprüft; mittel, falls Prüfstatus unklar).** YAML Z. 254–262 und 317–336, EXPLAINER Z. 205–206, README Z. 54–71. Der Status “agent-reviewed” und die Angabe der Modelle sind transparent. Dass separate Sessions desselben Modells gelesen haben, ist keine unabhängige menschliche Fachprüfung; das sagt das Paket selbst. Verweise auf `pruefungen/` habe ich auf ausdrücklichen Wunsch nicht verfolgt und deren Erfolge nicht als eigene Evidenz verwendet. Die externe Registry prüft ihrerseits mit eigenem Comparator und Kerneln; selbst eine grüne repo-eigene CI ersetzt das nicht. Die konkrete Modellbezeichnung älterer ChatGPT-Lesungen habe ich nicht unabhängig verifiziert.

**Mögliche Ablehnungs-/Überarbeitungsgründe:** Mechanisch fehlschlagender Comparator, nicht zulässige Axiome im Abhängigkeitsbaum, Toolchain-/Renderfehler oder falsche Projektpfadangabe; beim Editorial Review unklare vollständige Voraussetzungen, übertriebene Prioritäts- oder Oszillationsbehauptungen oder ungenügende Abgrenzung der älteren Arbeiten. Nach meiner Lesung ist vor allem K6/K8/K10/K11 redaktionell relevant. Die überlange bevorzugte Challenge-Oberfläche ist ein überprüfbarer Warnpunkt, aber nicht die harte Grenze. Eine bekannte Teilbehauptung, beispielsweise die Instabilität mit drei Stufen, ist dagegen kein Ausschlussgrund, wenn korrekt zugeschrieben und zusammen mit echten Forschungsresultaten formalisiert.

## 5. Ausführung und Grenzen meiner Prüfung

**Eigenständig ausgeführt (exakter gepinnter Commit, lokale Lesekopie):**

- Lean-Toolchain installiert: `Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)`.
- Abhängigkeiten auf die in lake-manifest.json festgelegten Revisionen ausgecheckt und Mathlib-Cache geladen. 9.211 Dateien geladen und dekomprimiert. Die erste Cache-Anfrage scheiterte am nicht beschreibbaren Home-Verzeichnis; mit lokalem Cache-Verzeichnis erfolgreich wiederholt.
- `lake build Challenge Solution`: **Exitcode 0**, “Build completed successfully (18570 jobs).” Die einzigen Warnungen in diesem Lauf sind die acht erwarteten `sorry`-Lücken in Challenge, Z. 268, 276, 371, 378, 523, 655, 752, 814. `Solution` wurde erfolgreich gebaut.
- `lake build SIRS` zusätzlich: **Exitcode 0**, “Build completed successfully (18615 jobs).” Das schließt die ganze produktive Bibliothek einschließlich der nicht direkt von Solution importierten Module ein.
- Eigenes Audit in einer separaten Lean-Datei mit `public import Solution` und je einem `#print axioms` für alle acht Theoreme: Ausnahmslos Ausgabe `[propext, Classical.choice, Quot.sound]`. Keine zusätzliche Axiom-Abhängigkeit in der ausgegebenen Liste. Dies ist der von Lean berichtete Axiombefund, **kein** unabhängiger Kernel-Replay.
- Zusätzlich wollte ich den genau passenden `lake comparator` mit nanoda und con-ron in einer frisch ungebauten Projektumgebung mit den gepinnten Mathlib-Cachedateien ausführen. Er stoppte **vor dem Vergleich**, bereits bei “Resolving dependencies”, mit `bwrap: Can't create file /root: Read-only file system` und Exitcode 1. Das ist ein Fehler der lokalen Sandbox, kein festgestellter Fehler des Beweises oder der verglichenen Typen. Ich habe den Sandboxschutz nicht deaktiviert. **Comparator und die beiden unabhängigen Kernel sind in dieser Lesung daher nicht erfolgreich ausgeführt worden.**

Die erfolgreiche Übersetzung und die Axiomausgaben sind deutlich mehr als ein Sichttest; eine verifizierte Challenge/Solution-Übereinstimmung im Registry-Sinn bleibt trotzdem vorzunehmen. Der entscheidende Abgleich ist der von Palomar geschützte Verifikationslauf am eingereichten SHA.

Nicht geprüft wurden unabhängig: der vollständige mathematische Beweis jeder importierten Library-Deklaration auf Papier, die historischen internen Gegenlesungen, Palomars tatsächlich geschützter Verifikationslauf, vollständige Neuheit sowie unzugängliche Literatur. Kein Repository-Push, keine Einreichung vorgenommen.

**Modell:** OpenAI ChatGPT (Dot); die genaue Modellversionsbezeichnung ist in dieser Sitzung nicht verlässlich verfügbar. Ich würde keine spezifische GPT-Versionsnummer in die Metadaten aufnehmen, ohne sie verifizieren zu können.
