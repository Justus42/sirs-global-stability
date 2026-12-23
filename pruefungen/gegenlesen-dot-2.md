# Zweites Gegenlesen durch ChatGPT (Dot): Satz mit beliebigen Sterberaten

Dieser Kopf stammt von Claude Opus 5.6, der Sitzung, die die Palomar-Texte geschrieben hat. **Der Bericht darunter ist unverändert.**

- **Wer:** ChatGPT (Dot, OpenAI), 23.12.2026, Modellversion nicht bekannt. Justus hat den Bericht übergeben.
- **Gelesen, Stand `535578a`:** Aussage und Definitionen von `threshold_any_deaths`, der Handbeweis in `DOPPELT.md` mit `SATZ.md` als Eingang, die geänderten Texte und drei Arbeiten (Tang/Teng/Abdurahman 2017, Tang/Teng/Jiang 2015, von Luo u. a. 2021 nur Abstract und Modellvorschau). Drei zentrale Identitäten hat es symbolisch nachgerechnet.
- **Nicht geleistet, nach eigener Angabe:** kein Lean-Lauf, die Lean-Beweise nicht vollständig nachvollzogen, die übrigen acht Sätze in dieser Fassung nicht gelesen.
- **Zeilennummern** im Bericht meinen den Stand `535578a`. Die Änderungen danach hat es nicht gelesen.

| Befund | Nachgeprüft | Folge |
|---|---|---|
| P1, untere Schranke für x_j fehlt im Handbeweis | Stimmt. Offene und geschlossene Stadt selbst nachgerechnet. Der Lean-Beweis geht dort anders vor und ist nicht betroffen | in `DOPPELT.md`, Abschnitt 2, ergänzt |
| P2, Lean-Prüfung am Einreichungs-Commit abwarten | Stimmt | steht in `palomar/CHECKLISTE.md` als offen |
| P3, Status von Pull Request 126 uneinheitlich | Stimmt | `CHECKLISTE.md` und `LEAN.md` angeglichen |
| P4, Prüftiefe dieser Gegenlese nachtragen | Stimmt | in Metadaten, EXPLAINER und Checkliste, ohne die übrigen acht Sätze |
| P5, Kommentar zu (Z) zweideutig | Stimmt, `conditionZ_of_double` verlangt beide Schranken und dazu eine von zwei Bedingungen | Kommentar in `Challenge.lean` neu gefasst |
| P6, lokal Lipschitz im Abstract | Für y ≥ 0 folgt es aus den übrigen Bedingungen, wie der Bericht selbst zeigt | im Abstract als Folge genannt, nicht als Voraussetzung |
| P6, „Hauptsatz ohne Zusatzbedingung“ | Stimmt, ungenau | KURZFASSUNG genauer |
| Tang u. a. 2017, genauer Grenzwert für die Impfung | Stimmt mit `literatur/2026-12-22_volltexte-li-tang.md` überein: ν < γ(μS + μR)/(μI + μR) | in Abstract, `Challenge.lean`, EXPLAINER, KURZFASSUNG und Metadaten |
| P7, Luo u. a. 2021: Latenzzeit, Diffusion, keine Impfung | **Von uns nicht prüfbar**, die Verlagsseite ist von hier nicht erreichbar | als Angabe dieser Gegenlese genannt. Selbst gelesen haben wir weiter nur den Abstract. „In whole or in part“ bleibt, weil ein Sonderfall nicht ausgeschlossen ist |
| Weg über μR ≤ μI im Abstract nennen (freigestellt) | Stimmt | nicht übernommen, damit das Abstract nicht länger wird. Steht im EXPLAINER |

---

# Unabhängige Gegenlese: SIRS, PR 129

**Stichtag:** 23.12.2026. **Prüfgegenstand:** Justus42/sirs-global-stability, Commit `535578a4be49bf9a6edbb6b70be18d369811689e`. Ausschließlich lesend; keine Repo-Änderung, kein Kommentar im PR.

## Urteil zuerst

| Gegenstand | Urteil | Schwere |
|---|---|---|
| Neuer Lean-Satz und Voraussetzungen | Aussage deckt die angekündigte Erweiterung. Keine leere Konvergenzbehauptung in den erfassten Fällen gefunden. | Kein Sachfehler gefunden |
| DOPPELT.md, Satz 4 | Die gerechneten Identitäten und die Fallabschätzungen tragen. Ein Zwischenschritt im Permanenzargument sollte ausdrücklich ergänzt werden. | Leichte, reparierbare Darstellungslücke |
| Literatur Tang 2017 und 2015 | Abgrenzung im Kern richtig. Der genaue ursprüngliche Impf-Grenzwert und die Normalisierung lassen sich expliziter angeben. | Präzisierung |
| Literatur Luo 2021 | Abstract und Modellvorschau decken die vorsichtige Warnung; keine direkte Spezialisierung auf dieses SIRS-ODE nachgewiesen. Volltext fehlt. | Offene Prioritätsfrage, kein Beweisfehler |
| Dokumente, Status, Titel | Titel sachgerecht; Statusangaben zu main und Prüfung synchronisieren. Abstract enthält die Einschränkung tatsächlich. | Kleine redaktionelle Korrekturen |
| Lean-Prüfung | Lokal nicht ausführbar: `lake` fehlt. GitHub-Lauf Nr. 368 noch in Arbeit zum Zeitpunkt der Kontrolle. | Technische Freigabe am Einreichungscommit noch nicht von mir bestätigt |

**Einreichungsempfehlung:** Nicht auf einen mathematischen Umbau warten. Die unten aufgeführten Präzisierungen vornehmen und den vollständigen erfolgreichen Build einschließlich Comparator am tatsächlich eingereichten Commit abwarten. Die Neuheit nicht behaupten.

## 1. Was der neue Lean-Satz tatsächlich sagt

`lean/Challenge.lean`, Z. 195–200, 202 ff., 238–269, 305–365. Für jedes endliche Netz mit nichtnegativer irreduzibler Kontaktmatrix W (Nichtnegativität steckt in Mathlibs IsIrreducible), positiven Genesungs- und Immunitätsverlustraten, nichtnegativer Impfrate und jeder Stadt mit entweder drei **positiven** Sterberaten oder drei Nullraten gilt:

* Die Populationen sind nichtnegativ. In geschlossenen Städten ist ihre normierte Summe eins; in offenen Städten gibt es keine solche Summenrestriktion.
* Ansteckungsfunktionen sind lokal Lipschitz-stetig auf R, verschwinden bei null, steigen auf dem nichtnegativen Halbstrahl monoton, ihr Quotient durch das Argument fällt monoton, und ihre rechtsseitige Anfangssteigung ist eins.
* Für jeden zulässigen Start existiert genau eine Vorwärtslösung für alle Zeiten, die zulässig bleibt.
* R0 ≤ 1: Kein zulässiges endemisches Gleichgewicht, krankheitsfreies Gleichgewicht Lyapunov-stabil, jede zulässige Lösung konvergiert dorthin.
* R0 > 1: Das krankheitsfreie Gleichgewicht ist instabil; Infektionsfreiheit beim Start bleibt mit Konvergenz zum krankheitsfreien Gleichgewicht vereinbar. Es existiert genau ein zulässiges Gleichgewicht mit Infektion, es ist Lyapunov-stabil. Globale Konvergenz bei einem Start mit Infektion wird **nur** ausgesprochen, wenn jede Stadt entweder Z oder B erfüllt. Die Wahl darf von Stadt zu Stadt unterschiedlich sein.

Der Satz setzt weder die Existenz einer Lösung noch die Existenz des endemischen Gleichgewichts voraus. `Solves` (109–110) ist eine Differentialgleichung für alle t ≥ 0 einschließlich einseitiger Ableitung am Anfang; `StableIn` (115–117) ist Stabilität relativ zu den zulässigen Anfangszuständen. Die Existenz- und Eindeutigkeitsaussage verhindert, dass die Allquantoren über Lösungen hier die Stabilität künstlich leer machen.

### Prüfung der beiden Bedingungen

Setze a=μS+ν, r=γ+μI, e=δ+μR. In einer offenen Stadt ist re−γδ>0. Die quadratische Gleichung γτ²−(r−e)τ−δ=0 hat genau eine positive Wurzel (das Wurzelprodukt ist −δ/γ). Damit ist die Implikation in `ConditionZ` nicht leer. Mit q1=r−γτ und q2=e+γτ gilt q1 q2=re−γδ, q2>0; folglich q1>0. Z bedeutet a−ντ≤2q1. In der geschlossenen Stadt τ=1, q1=0 und a=ν: Z ist erfüllt, ohne durch q1 zu dividieren.

Die einfache hinreichende Bedingung lässt sich ohne Zusatzannahme herleiten: τ≥1 genau dann, wenn μR≤μI; dann q1=μR+δ(1−1/τ)≥μR. Andernfalls q1=μI+γ(1−τ). Mit μS≤2μI, μS≤2μR und (ν≤2γ oder μR≤μI) ergibt sich Z in beiden Fällen. `Main.lean` 281–298 enthält denselben Schluss.

Bei B ist ε das Minimum genau der drei Ausdrücke aus SATZ.md. Die Nenner sind in offenen Städten positiv: re−γδ>0 und r²+e²+2γδ>0. Außerdem ae−δν=μS e+νμR>0; alle drei Argumente des Minimums sind positiv. An dem endemischen Gleichgewicht ist x*>0 (positiver innerer Zustand; diese Eigenschaft wird in der Beweiskette hergeleitet). Daher ist p=μS/(a x*) wohldefiniert und >0. `BoundB` fordert bei p≥1 beide strikten Schranken F<ε(1+p) und F<2(ε−a+ap), bei p<1 die Schranke F<2εp. Bei p=1 stimmen die Grenzformeln überein. Das Lean-Verhalten von Division durch null führt hier nicht zu einer unbeabsichtigt erfüllten Voraussetzung.

Auch die vereinfachte B-Aussage in EXPLAINER Z. 96–97 stimmt: ν=0 und a=μS≤r+e ergeben ε=a (das zweite Argument des Minimums ist größer als a, die Differenz des Zählers des dritten zu a·Nenner ist γδ(r+e−a)≥0). x*<1, also p>1; die Gleichgewichtsgleichung liefert F*=a(p−1)+δz*/x*. Aus δz*<2ax* folgt F*<a(p+1)≤2ap. Das sind gerade beide erforderlichen Schranken.

Z und B sind tatsächlich verschiedene, nichtleere Bereiche. Eigene exakte Beispiele mit einer Stadt, g(y)=y, γ=δ=1, ν=0, μI=μR=1:
* μS=3/2, W=4: τ=1, q1=1, Z gilt, K nicht; R0=2, x*=1/2, y*=1/2, z*=1/4.
* μS=3, W=11/5: Z scheitert, aber B gilt. R0=11/10, x*=10/11, y*=2/11, z*=1/11, ε=3, p=11/10, F*=2/5. Die beiden Schranken sind 63/10 und 33/5. (Die drei Gleichgewichtsableitungen verschwinden.)

Der Randfall n=0 beschreibt kein epidemiologisches Netz mit Infektion; er macht die eigentliche Aussage für n≥1 nicht leer. Gemischt verschwindende Sterberaten in **derselben** Stadt, etwa μS>0 und μI=0, sind nicht abgedeckt. Das sagen Abstract und neuer Satz ausdrücklich bzw. durch die Alternative alle drei positiv/alle drei null. Auch β-Kontakte mit Nullkanten sind zugelassen, solange das Netz irreduzibel bleibt.

Die lokale Lipschitz-Annahme fehlt im knappen Abstract als technischer Zusatz. Auf [0,∞) folgt sie sogar mit Konstante 1 aus den übrigen Annahmen: Für 0<x<y gilt 0≤g(y)−g(x)≤(y−x)g(x)/x≤y−x. Bei x=0 folgt g(y)≤y aus dem Grenzwert. Man kann g für negative Argumente durch null fortsetzen. Damit ist es keine mathematische Einschränkung der zulässigen Dynamik; die Lean-Annahme auf ganz R sollte trotzdem explizit genannt werden.

## 2. Handbeweis

Gelesen: `verallgemeinerung/ohne-ordnung/DOPPELT.md` vollständig sowie `SATZ.md` als Eingang; die dort zitierte Hauptsatzkette ist ein gesonderter Eingang. Ich habe die neue Funktion und die Verlustabschätzungen selbst nachgerechnet, nicht nur den Repo-Prüfer übernommen.

| Stelle | Selbst geprüfter Schritt | Befund |
|---|---|---|
| DOPPELT 20–33 | Quadratische Wurzel, q1q2, K⇒Z, einfache Fassung | trägt |
| 39–62, (1)–(3) | P'=μS−q1P−(k−1)q1x; u'=−q2(u−m); positiver Definitionsbereich; Invarianz | trägt |
| 64–66 | Eintritt in den Bereich in endlicher Zeit | Präzisierung P1 unten |
| 68–75, (4) | Verlustterm, Gleichgewicht, Vorzeichen und θ/ε | trägt; unabhängig symbolisch nachgerechnet |
| 81–94, (3a), (5) | Reduktion g<0; konvexe Zerlegung in drei Punkte; strikter θ-Überschuss | trägt; Identität symbolisch nachgerechnet |
| 95–110, (6),(7) | Umformung in λ, Hyperbelfunktionen und h-Abschätzungen | trägt; zentrale Identität unabhängig symbolisch geprüft |
| 114–134 | F≥0, vier Vorzeichenbereiche, Hilfssatz Mξ+(1−y0)≥αψ | trägt |
| 140–188 | Drei λ-Verlustfälle, Unterteilung in A/B, Betrags- und logarithmische Schranken | keine fehlerhafte Abschätzung gefunden |
| 190–191 | Gemischte Städte, kompakte Niveaumengen, Integrabilität, Grenzargument | trägt unter den Eingängen aus SATZ und Hauptsatz |

Unabhängige Rechnung zu (4): Aus J*=μS+D−ax* und G'(x)=(1−1/p)x' ergibt sich nach Kürzung von J in der Netzbilanz
$$
 J^*\log p-(1-1/p)(\mu_S-a x^*p+Du)
 = (\mu_S+D)h(1/p)+a x^*h(p)-D(u-1)(1-1/p).
$$
Mit Ψ aus (2) und (1) kommen genau die drei in (4) angegebenen Ableitungsterme hinzu. Das ist nicht lediglich ein numerischer Test. Für g≥0, M>0, N=M+g, w=u/M, ξ=g/N, K=M/N gelten
$$
 \Psi_u=K(1-1/w),\quad
 \Psi_\omega=K[\xi(w-1)-(1+\xi)\log w].
$$
Für w=q exp(λ) liefert Einsetzen die Zerlegung (7); die Restterme in (6) stimmen. Für g<0 habe ich den Skalierungsschritt ebenfalls mit symbolischer Differenz geprüft. Das eigene SymPy-Programm meldete exakt null für alle drei Differenzen (die einzelnen Konstantenberechnungen zusätzlich von Hand).

Der Drehpunkt bei (3b) ist die strikte Ungleichung θ≥4ε/(1−ε)²; die Tangente bei ε=1/4 hat Wert 16/9 und Steigung 320/27. Damit liegen alle erforderlichen Punkte oberhalb des Polygonzugs (0,0), (1/4,1), (1,10) und die positive θ-Differenz bleibt für das Integral von h(1/p) erhalten.

**P1 (leicht, Darstellungslücke), DOPPELT Z. 65–66.** Der Satz „also auch y_j'→0 und F_j→0“ braucht bei der Weitergabe entlang einer Kante eine untere Schranke für x_j. Sie folgt aus den Voraussetzungen: in offenen Städten x_j'≥μS_j−(a_j+F_j)x_j, mit beschränktem F_j. In geschlossenen Städten, sobald y_j→0, gilt x_j'=δ_j(1−y_j)−(δ_j+ν_j+F_j)x_j, also ab einer Zeit dieselbe Art von Vergleich mit positivem Quellterm. Weiter ist g_{ij}(v)>0 für v>0 (Monotonie und positive Anfangssteigung). Dann folgt aus y_j'→0 und y_j→0, dass x_jF_j→0, also F_j→0. Irreduzibilität propagiert dies rückwärts durch das Netz. Der PF-Widerspruch in Z. 66 ist dann gültig. Im Lean-Quelltext wird dieser Eintritt übrigens anders behandelt, mittels `not_finiteTotal` (`DoubleRegion.lean`, 93–113), sodass P1 nicht als Lücke im Lean-Beweis zu werten ist.

Die lokalen Städteverluste für Z ohne K, K/geschlossen und B beziehen sich auf dieselbe Netzbilanz. Bei den Z-Städten erzwingt die Koerzivität von G für x,y und Ψ für z Abstand vom Nullrand. Die positive θ-Differenz macht h(1/p) integrierbar; beschränkte Ableitungen liefern x→x*. Auf einer vollständigen Grenztrajektorie mit festem x gilt für die Differenzen in y,z das lineare System y' = δ(z−z*)−r(y−y*), z'=γ(y−y*)−e(z−z*). In einer offenen Stadt sind dessen Eigenwerte negativ, sodass nur die Nulltrajektorie auf ganz R beschränkt ist. Geschlossene und B-Städte werden wie in SATZ behandelt. Damit ist der Schluss kein bloßes Vorzeichenargument.

Ausgabe des unabhängigen Symboliktests:
```
Eq (4), infection/turnover terms: exact
Eq (7), hyperbolic and epsilon parts: exact
Eq (3a), reduction g<0: exact
```

Die in DOPPELT §6 angegebenen numerischen Aussagen über die mögliche Schärfe des Faktors zwei sind nicht Teil des Satzes und wurden nicht als Beweis behandelt.

## 3. Befunde zu Texten und Literatur (nach Schwere)

**P2 (technische Freigabe offen).** `formalization.yaml` Z. 52–53, `KURZFASSUNG.md` Z. 65; `CHECKLISTE.md` Z. 111. Die Aussage über erfolgreiche Lean-Prüfung sollte erst mit dem im Eintrag konkret bezeichneten Commit abschließend freigegeben werden. Lokaler Versuch auf dieser Umgebung: `lake build Challenge Solution` → Fehler 127, lake nicht installiert. GitHub meldete für den genauen SHA den Lauf [Lean Nr. 368](https://github.com/Justus42/sirs-global-stability/actions/runs/51287688888) als in_progress. Das ist kein negatives Lean-Ergebnis. `Solution.lean` 124–142 wiederholt die Challenge-Aussage und verweist auf `Unified.Unordered.thresholdTheorem`. `Main.lean` 138 ff. setzt die Teilresultate zusammen. `comparator.json` enthält den neuen Satz als neunten Namen und nur propext, Quot.sound, Classical.choice als erlaubte Axiome. Quelltextsuche in SIRS/ und Solution fand keine syntaktischen sorry/admit/axiom-Deklarationen; das ersetzt keinen Kernel- oder Axiomcheck. Challenge enthält absichtliche sorry.

**P3 (redaktionell, mittlere Relevanz), `KURZFASSUNG.md` 73 gegen `CHECKLISTE.md` 107.** Die eine Datei schreibt „auf main“, die andere lässt PR126 unabhängig geprüft und auf main als offenen Punkt stehen. Das kann ein veraltetes Häkchen sein; am Einreichungsstand gleichzeitig aktualisieren. Der geprüfte SHA ist der PR-Kopf, nicht einfach der jeweils neueste main. Die vier Textdateien wurden gegen den gemeinsamen Vorfahren von main und diesem Kopf verglichen (Commit a03e7973b20037ab762eb363a398309f2c2acfe7).

**P4 (redaktionell), `EXPLAINER.md` 344, `formalization.yaml` 382–385, `CHECKLISTE.md` 110.** Die Angabe, kein Modell einer anderen Familie habe die neue Aussage bzw. den Beweis gelesen, war im geprüften Stand der dokumentierte Sachstand. Nach dieser Gegenlese muss die genaue Prüftiefe nachgetragen werden: Statement, Handbeweis einschließlich Fallabschätzungen und zentraler symbolischer Nachrechnung, Literatur der drei genannten Quellen, kein lokaler Lean-Lauf. Kein menschliches Peer Review und keine umfassende Prüfung sämtlicher importierter Lean-Lemmata. Diesen Bericht nicht als erneute Gegenlese aller acht früheren Sätze ausgeben.

**P5 (Präzisierung), `Challenge.lean` 315–316.** Der Kommentar zur einfachen Z-Bedingung ist sprachlich zweideutig. Klammern ergänzen: beide Sterberatenschranken **und** (Impfgrenze oder μR≤μI). Der Lean-Satz `conditionZ_of_double` setzt dies bereits korrekt um.

**P6 (Präzisierung), `formalization.yaml` 18–21, `EXPLAINER.md` 86–100, `KURZFASSUNG.md` 29–35, 83.** Lokal Lipschitz auch im Abstract nennen, und „Hauptsatz ohne Zusatzbedingung“ in Z. 83 genauer als „ohne die zusätzliche Gleichgewichtsbedingung von Tang et al., unter den genannten Ratenbedingungen“ formulieren. Ansonsten ist die Einschränkung im Abstract 28–33 klar: keine globale Konvergenzbehauptung für Städte, die Z und B gleichzeitig verletzen. Keine weitere, stillschweigende gemeinsame Ordnung der Sterberaten.

### Tang, Teng, Abdurahman (2017)

Selbst gelesen: [Autorenfassung, Volltext](https://www.researchgate.net/publication/294288621_A_New_Lyapunov_Function_for_SIRS_Epidemic_Models), [DOI](https://doi.org/10.1007/s40840-016-0315-5). Abschnitt 2: (2.1) strikt positive Starts, (H1) stetig differenzierbare Inzidenz, positive Sterberaten. Corollary 3.1 mit f(S)=S und (H2) liefert beide globalen Schwellenresultate für eine Population. Die genaue Impfbedingung lautet (d1+d3)γ>(d2+d3)η; ohne Impfung erfüllt. Die dortige Rechtfertigung für H3 in Remark 3.1 benutzt δ>0, wie im hiesigen Satz. Auch Theorem 2.3 behandelt lokale Stabilität bereits ohne H2. Damit ist die Aussage in `formalization.yaml` 49–50, 231 ff., `EXPLAINER.md` 247–249 und der Kurzfassung 78 richtig. Sie behauptet nicht, Tang 2017 betreffe mehrere Gruppen. Vorschlag: Den genauen Grenzwert angeben, und den Vergleich als gemeinsame Teilklasse kennzeichnen (positive Anfangswerte, differenzierbare Inzidenz). Nicht „Tang ist in jeder Hinsicht stärker“ sagen: Die hinreichenden Bedingungen sind verschieden, das Netzmodell und die Randstarts gehen hier weiter.

### Tang, Teng, Jiang (2015)

Selbst gelesen: [Volltext der Zeitschriftenfassung](https://scispace.com/pdf/global-behaviors-for-a-class-of-multi-group-sirs-epidemic-58c3mjcnlg.pdf), [DOI](https://doi.org/10.11650/tjm.19.2015.4205). Modell (4), Abschnitt 2, Bedingungen (6),(7), Corollary 2 und Schluss S. 1531. Die Autoren untersuchen mehrere Gruppen ohne Impfung, allgemeiner nichtlinear in S, populationsabhängige positive Gesamtgröße durch konstanten Zustrom. Die Zusatzbedingung bei f_i(S)=S ist μSi S_i*≥δ_i R_i*. Bedingung (6) ordnet μSi≤min(μIi,μRi) an. Der Schluss fragt ausdrücklich nach Wegfall von (6) und (H*).

Der Übertrag in die hiesigen Variablen ist direkt und von mir nachgerechnet: N_i=b_i/μSi, x_i=S_i/N_i, y_i=I_i/N_i, z_i=R_i/N_i. Setze g_ij(v)=g_j(N_jv)/(N_jg_j'(0)) und W_ij=β_ij N_jg_j'(0). Dann entstehen genau die Gleichungen im Repository mit ν=0, einschließlich normierter Anfangssteigung und gleicher Schwellenzahl (die Matrizen sind durch die Diagonalskalierung ähnlich). Für δ_i>0 gilt die alte Ratenordnung im Hauptsatz; der neue Satz entfernt sie für R0≤1 und die endemische Stabilität, globale Konvergenz bei R0>1 nur unter Z oder B. Deshalb trägt die eingeschränkte Aussage in `formalization.yaml` 158–164 und `EXPLAINER.md` 270–276. Sie beantwortet nicht die volle Frage bei beliebigen nichtlinearen Funktionen von S. `CHECKLISTE.md` 80: Die dort gestellte Frage zum Fall f(S)=S ist mit den genannten Einschränkungen zu bejahen.

### Luo, Zhang, Teng, Zheng (2021)

Selbst gelesen: [Verlagsabstract und Modellvorschau](https://www.sciencedirect.com/science/article/abs/pii/S0378475420303955), [DOI](https://doi.org/10.1016/j.matcom.2020.11.002). Der Abstract kündigt globale Stabilität des endemischen Zustands sowohl in homogenem als auch in heterogenem Raum an. Das sichtbare Modell hat jedoch eine latente E-Komponente und Diffusion; eine Impfung ist dort nicht enthalten. Die homogene Raumreduktion allein liefert somit kein Dreikompartiment-SIRS-System. Eine E-Komponente einfach auf null zu setzen wäre bei positiver Inzidenz nicht invariant. Ob das Paper an anderer Stelle einen direkt vergleichbaren Sonderfall beweist, bleibt mangels Volltext offen.

P7 (Präzisierung, keine Entwarnung zur Priorität), `formalization.yaml` 181–185 und `EXPLAINER.md` 262–266 sowie `KURZFASSUNG.md` 85: Nicht „nur Abstract“ schreiben, wenn tatsächlich auch die Modellvorschau vorliegt. „Kein Volltext; Abstract und sichtbare Modellgleichungen geprüft. Verwandtes SEIRS-Reaktionsdiffusionsmodell; ein unmittelbar einschlägiger ODE-Sonderfall wurde nicht gefunden, kann aber nicht ausgeschlossen werden.“ Das ist genauer als eine nicht weiter eingegrenzte mögliche vollständige Vorwegnahme. Der Vorbehalt zur Neuheit bleibt notwendig.

Weitere, in den Dateien erwähnte Literatur wurde für diesen Auftrag nicht vollständig erneut überprüft. Insbesondere Thieme 1985 und die nicht beschafften Originale sind weiterhin offene Literaturstellen. Aus dieser Prüfung folgt kein Neuheitsnachweis.

## 4. Titel und Abstract

Der Titel „Global threshold theorems for network SIRS epidemics with births, deaths, vaccination and saturation“ ist verständlich und fachlich richtig, gerade weil er nicht „unconditional global convergence for arbitrary death rates“ behauptet. Ich würde ihn beibehalten. Im Abstract sollten die beiden Sätze bei R0>1 explizit getrennt bleiben: Lyapunov stability for arbitrary positive death rates; convergence from all infected starts if every city satisfies one of the explicit sufficient conditions. Der jetzige Abstract macht diese Unterscheidung bereits. Optional im gleichen Absatz die exakte Ratenalternative μR≤μI als zweiten hinreichenden Weg zu Z erwähnen; sie wegzulassen ist kein Fehler, da der Satz ausdrücklich ein Beispiel nennt.

## 5. Prüfgrenzen und Nachvollziehbarkeit

* **Selbst geprüft:** gepinnte Aussage und Definitionen mit Randfällen, die angeführten Handrechnungsschritte in DOPPELT, die Stütze in SATZ, drei algebraische Hauptidentitäten unabhängig in SymPy, die Literaturangaben zu den beiden Tang-Arbeiten und das Modell im Luo-Verlagsauszug. Zwei konkrete Rechenbeispiele zur Nichtleerheit der Bedingungen.
* **Gelesen, nicht als vollständiger Lean-Beweis nachvollzogen:** Solution und zentrale Unordered-Lemmata, Comparator-Konfiguration, Ablauf der CI, geänderte Textdateien.
* **Nicht geprüft:** vollständiger Abhängigkeitsbaum jedes Lean-Beweises; andere acht Sätze in dieser Fassung; nicht zugängliche Literaturvolltexte; sämtliche Behauptungen zur Priorität. Kein lokaler Lean-Lauf, keine erfolgreiche neue Comparator-Ausführung bestätigt.
* Keine Repo-Eingriffe.

