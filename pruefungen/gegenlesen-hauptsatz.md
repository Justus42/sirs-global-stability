# Gegenlesen des Handbeweises zum Hauptsatz

Dieser Kopf stammt von Claude Opus 5.6, der Sitzung, die die Palomar-Texte geschrieben hat. **Der Bericht darunter ist unverändert.**

- **Wer:** ein KI-Modell außerhalb dieses Projekts, 22.12.2026. Der Bericht nennt kein Modell, **der Name ist noch offen**. Justus hat ihn übergeben.
- **Gelesen:** `verallgemeinerung/hauptsatz/SATZ.md` und `lean/Challenge.lean` am Stand `ae923bb`. Der Beweis wurde von Hand nachgerechnet, dazu kamen eigene Zahlentests.
- **Nicht gelesen:** `lean/SIRS/`, die Handbeweise der übrigen Sätze, `pruefungen/`. Lean lief nicht, Neuheit wurde nicht geprüft.
- **Zeilennummern** im Bericht meinen den Stand `ae923bb`, nicht den heutigen Text.

| Befund | Nachgeprüft | Folge |
|---|---|---|
| Zulässige Starts und „stabil“ sind im Satz nicht definiert, Starts ohne Infektion bei R0 > 1 fehlen dort | Stimmt. Das Beispiel mit Summe 2 in einer geschlossenen Stadt (Bericht 7.3) habe ich nachgerechnet | in `SATZ.md`, Abschnitt 2, übernommen. `EXPLAINER.md` und Kurzfassung hatten dieselbe Lücke, dort ergänzt. `Challenge.lean` ist richtig |
| Geschlossene Städte müssen vor der Wahl von w abgetrennt werden | Stimmt, die Formel für w in Fall I und IIa hat dort 0 im Nenner | eigener Fall vor Fall I und II, mit ausgeschriebener Formel für E |
| Lösungen, Positivität, Vektor v, Gewichte c und Schritt 4 nur angeführt | Stimmt | ausgeschrieben, „Vorbereitungen“ (a) bis (d) und Schritt 4 |
| Instabilität und „kein weiteres Gleichgewicht“ nicht gefolgert | Stimmt | in Schritt 4 und Abschnitt 4 ergänzt |
| „Schwächste Bedingung“ (K) behauptet zu viel | Stimmt, Optimalität ist nicht gezeigt | „eine schwächere hinreichende Bedingung“. Die Palomar-Texte und Lean nennen (K) nicht |

Abgelehnt wurde nichts. Die ergänzten Stellen hat dieses Modell nicht gelesen.

---

# Unabhängige Gegenlese des Netzwerk-SIRS-Hauptsatzes

**Datum:** 22. Dezember 2026  
**Repository:** Justus42/sirs-global-stability  
**Geprüfter Stand:** `ae923bb68ad5d930f624b680c16e4ee9d309f500`  
**Hauptquelle:** [verallgemeinerung/hauptsatz/SATZ.md](https://github.com/Justus42/sirs-global-stability/blob/ae923bb68ad5d930f624b680c16e4ee9d309f500/verallgemeinerung/hauptsatz/SATZ.md)  
**Vergleich am Ende:** [lean/Challenge.lean](https://github.com/Justus42/sirs-global-stability/blob/ae923bb68ad5d930f624b680c16e4ee9d309f500/lean/Challenge.lean)  
**Status:** unabhängige KI-Gegenlese eines Handbeweises; kein Lean-Kernelzertifikat, keine Neuheitsfeststellung.

## 0. Urteil

**Ich habe keinen mathematischen Fehler gefunden, der den Hauptsatz widerlegt.** Die zentralen Lyapunov-Identitäten, sämtliche Fallaufteilungen der Abschätzung, insbesondere IIc, und das Argument für die Auslöschung einschließlich des Grenzfalls R₀ = 1 tragen nach meiner eigenen Nachrechnung. Die im Text nur knapp angeführten Hilfsschritte lassen sich mit Standardargumenten ergänzen.

Das ist nicht gleichbedeutend mit einer formalen Verifikation. Ich sehe einige darstellerische Lücken bzw. Stellen, an denen eine Einreichung präziser formuliert werden sollte:

1. Der Satz muss ausdrücklich über **zulässige** Starts quantifizieren: In geschlossenen Städten ist die Summe 1 vorgeschrieben (§ 2, Z. 36, 47).
2. In § 3 sollte man geschlossene Städte vor der Wahl der offenen Gewichte absondern. Andernfalls läuft Fall IIa bei geschlossenen Städten in eine Division durch null; die spätere Behandlung mit π = 1 erlaubt die Korrektur (§ 3, Z. 109–138).
3. Existenz globaler Lösungen, sofortige strikte Positivität bei Infektion, Perron-Frobenius-Vektoren und das Konvergenzargument bei R₀ > 1 sind im Handbeweis hauptsächlich angeführt, nicht ausgeführt (§ 3, Schritt 4; § 7, Z. 219). Ich gebe die fehlenden Argumente unten.
4. Die Instabilität des krankheitsfreien Gleichgewichts bei R₀ > 1 und die Nichtexistenz eines endemischen Gleichgewichts bei R₀ ≤ 1 werden nicht ausdrücklich aus den bereits gewonnenen Aussagen abgeleitet. Beides folgt einfach.
5. „Schwächste Bedingung, die der Beweis … trägt“ (§ 2, Z. 63) ist zu stark formuliert, wenn damit Optimalität behauptet wird. Gezeigt wird, dass (K) hinreichend ist, nicht, dass keine schwächere Voraussetzung dieselbe oder eine andere Gewichtewahl erlaubt.

### Prüftabelle

| Stelle in SATZ.md | Urteil | Grund |
|---|---|---|
| § 2, Z. 25–45: Modell, Sättigung, R₀ | richtig | Formeln, Normierung, Lipschitz-Eigenschaft nachgerechnet |
| § 2, Z. 47: Startmenge | Lücke in der Formulierung | Voraussetzung 3 muss bei „jedem Start“ mitgelesen werden |
| § 3, Z. 73–79: Lyapunov-Funktion und Gewichte | richtig, ergänzungsbedürftig | positive balancierte Netzgewichte existieren |
| § 3, Schritt 1, Z. 81–88 | richtig | direkte Ableitung und gerichtete Netzbilanz |
| § 3, Schritt 2, Z. 90–107 | richtig | Identitäten (1) und (2) stimmen |
| § 3, Fall I, Z. 109–117 | richtig | Koeffizienten stimmen; geschlossene Städte separat |
| § 3, Fall IIa, Z. 119–121 | richtig für offene Städte | Positivität von ρ und Zwischenwertargument tragen |
| § 3, Fall IIb, Z. 122 | richtig | H(c)<0 ergibt ρ>0 und R>1 |
| § 3, Fall IIa/b, Z. 125–134 | richtig | beide Vorzeichenfälle einschließlich C≥0 |
| § 3, Fall IIc, Z. 123, 136–140 | richtig | zusätzliche Quadratterme reichen; Gleichheitsfall stimmt |
| § 3, geschlossene Städte in Fall II | Lücke in der Fallorganisation | t=w=1 vor Anwendung von IIa festlegen; Z. 136 deckt die Rechnung |
| § 3, Schritt 3, Z. 142–143 | richtig | (K) folgt aus den Ratenordnungen; ν=γ gesondert |
| § 3, Schritt 4, Z. 145–146 | Lücke in der Ausführung | Positivität, Kompaktheit, Stabilität und Invarianzargument ergänzbar |
| § 3, Schritt 5, Z. 148–150 | richtig | Perron-Frobenius und monotone Fixpunktiteration |
| § 4, Z. 154–162 | richtig | Wurzel, Vorzeichen und Differentialgleichungen |
| § 4, Z. 165–177 | richtig | jede der fünf Ableitungsabschätzungen trägt |
| § 4, Z. 179–184 | richtig | Maximum und ω-Limes; gültig auch bei R₀=1 |
| § 4, Z. 186 | richtig | auf der infektionsfreien Teilmenge ist F=0 |
| § 2, Instabilität und Ausschluss weiterer Gleichgewichte | Lücke in der Ausführung | einfache Folgerungen, unten explizit |
| § 5, Z. 190–197 | richtig | Eigenwertelimination und Realteilpolynom |
| § 5, Z. 199–200 | richtig | strikte Subhomogenität auf positiven Infektionsvektoren |
| § 6, Z. 204–213 | nicht geprüft | Repo-Skripte nicht ausgeführt; stattdessen eigene Tests |
| § 1, Literatur-/PR-Bezüge; Z. 63, Optimalität von (K); § 7, Neuheit | nicht geprüft | keine Literatur- oder Altversionsprüfung in diesem Auftrag |

**Was ich gelesen habe:** die beiden oben bezeichneten Dateien am angegebenen Commit. Den Ordner `pruefungen/` habe ich nicht gelesen. Ich habe weder den Lean-Code ausgeführt noch die tatsächlichen Beweisdateien unter `lean/SIRS/Unified/` geprüft. Es wurde nichts im Repo geändert.

## 1. Was der Satz genau sagt (§ 2)

Es gibt endlich viele Städte. Jede Stadt enthält Empfängliche xᵢ, Infizierte yᵢ und Immune zᵢ, normiert auf eine feste normale Stadtgröße. In offenen Städten ist die aktuelle Stadtgröße nicht notwendigerweise 1. Mit

$$
F_i(y)=\sum_j W_{ij}g_{ij}(y_j)
$$

lauten die Gleichungen

$$
\begin{aligned}
\dot x_i&=\mu_{S,i}-(\mu_{S,i}+\nu_i)x_i+\delta_i z_i-x_iF_i(y),\\
\dot y_i&=x_iF_i(y)-(\gamma_i+\mu_{I,i})y_i,\\
\dot z_i&=\gamma_i y_i+\nu_i x_i-(\delta_i+\mu_{R,i})z_i.
\end{aligned}
$$

W ist nichtnegativ und irreduzibel; eine Stadt kann nicht als abgetrennter Netzteil existieren. Die Infektionswirkung darf gerichtet, ungleich und von jedem Städtepaar abhängig sein. Es gibt keine Wanderung zwischen Städten. γ und δ sind strikt positiv, ν≥0. Die Geburtenrate ist konstant μS, nicht proportional zur aktuellen Bevölkerung.

Je Stadt:

- 0≤μS≤μI und μS≤μR.
- Wenn ν>γ, zusätzlich μR≤μI.
- Wenn μS=0, dann μI=μR=0, und für zulässige Starts gilt x+y+z=1.
- Alle Anfangswerte sind nichtnegativ.
- Jede Funktion g=gᵢⱼ ist auf [0,∞) definiert, g(0)=0, monoton nicht fallend, g(y)/y für y>0 monoton nicht steigend, mit rechtsseitigem Grenzwert 1 bei null. Keine Differenzierbarkeit nötig.

Sei a=μS+ν, r=γ+μI, e=δ+μR. Der krankheitsfreie Zustand ist

$$
x^0=\frac{\mu_S e}{ae-\delta\nu},\qquad
z^0=\frac{\nu x^0}{e}
$$

in offenen Städten und x⁰=δ/(δ+ν), z⁰=ν/(δ+ν) in geschlossenen. Der Nenner offen ist μS e+νμR>0.

R₀ ist der Spektralradius von N mit Nᵢⱼ=xᵢ⁰ Wᵢⱼ/rⱼ. Da alle Kurven im Ursprung die Steigung 1 haben, ist dies tatsächlich die Next-Generation-Matrix des linearisierten Infektionssystems. Impfung reduziert x⁰; infektiöse Dauer ist 1/rⱼ.

**Schluss:** Es gibt genau eine globale Vorwärtslösung für jeden zulässigen Start und sie bleibt zulässig.

- Bei R₀≤1 ist der krankheitsfreie Zustand global asymptotisch stabil auf der zulässigen Menge; es gibt kein infiziertes Gleichgewicht.
- Bei R₀>1 existiert genau ein infiziertes Gleichgewicht. Es ist Lyapunov-stabil und zieht jeden zulässigen Start mit mindestens einem yᵢ(0)>0 an. Der krankheitsfreie Zustand ist instabil gegenüber zulässigen Störungen mit Infektion.
- Startet man ganz ohne Infektion, bleibt man infektionsfrei; auch bei R₀>1 konvergiert dieser Verlauf zum krankheitsfreien Zustand (§ 4, Z. 186).

„Stabil“ bedeutet hier nicht bloß Konvergenz, sondern: Für jede vorgegebene Umgebung gibt es eine kleinere, aus der jeder zulässige Verlauf für alle t≥0 in ersterer bleibt. Keine Konvergenzrate und kein Ausschluss vorübergehender Schwingungen werden behauptet.

## 2. Voraussetzungen, Lösungen und Rand

### 2.1 Sättigung und Lipschitz-Eigenschaft — richtig (§ 2, Z. 37–39)

Für 0<A<B folgt aus Monotonie und Quotientenbedingung

$$
0\le g(B)-g(A)\le (B-A)g(A)/A\le B-A.
$$

Der letzte Schritt benutzt den Grenzwert 1 und das Nichtsteigen des Quotienten. Für A=0 gilt 0≤g(B)≤B. Also ist g auf dem nichtnegativen Halbstrahl 1-Lipschitz. Außerdem g(y)>0 für jedes y>0: nahe null folgt dies aus dem Grenzwert, danach aus der Monotonie. „Fällt“ darf nicht strikt gemeint sein; der lineare Spezialfall wäre sonst ausgeschlossen.

Bei einem positiven Steigungsgrenzwert L≠1 kann man g/L und LW verwenden. Das geht nicht pauschal bei L=0 oder L=∞. In den Beispielen mit Parameter c ist c>0 vorauszusetzen.

### 2.2 Globale eindeutige Lösung und Beschränktheit — Lücke im Text, schließbar

Erweitere g außerhalb des nichtnegativen Halbstrahls etwa durch g(max(y,0)). Das Vektorfeld ist lokal Lipschitz (Produkte lokal Lipschitz-stetiger Funktionen), daher existiert lokal eine eindeutige Lösung. Auf den Koordinatenrändern ist

- bei x=0: x'=μS+δz≥0,
- bei y=0: y'=xF≥0,
- bei z=0: z'=γy+νx≥0.

Die nichtnegative Menge ist damit invariant (Standard-Invarianzsatz für quasipositive lokal Lipschitz-Vektorfelder). Direktes Summieren liefert für S=x+y+z:

$$
S'=\mu_S-\mu_S x-\mu_I y-\mu_R z\le\mu_S(1-S).
$$

Offen folgt S(t)≤max(S(0),1), geschlossen S'=0 und S(t)=1. Somit sind die Lösungen auf jedem Vorwärtsintervall beschränkt; der Fortsetzungssatz liefert globale Existenz. Das ist auch die in § 4, Z. 182 benutzte Schranke.

### 2.3 Positivität nach jedem infizierten Start — Lücke im Text, schließbar

Mit Variation der Konstanten in x'=μS+δz−(a+F)x ist x(t)>0 für t>0 in offenen Städten, auch wenn sie anfangs völlig leer sind. Geschlossen: Entweder x(0)>0, oder wegen S=1 ist z(0)>0 oder y(0)>0. Die Gleichung z'=γy+νx−ez und γ>0 erzeugen bzw. erhalten z>0; δ>0 erzeugt sodann x>0.

Ein positives yⱼ(0) bleibt für jede endliche Zeit positiv, da yⱼ'≥−rⱼyⱼ. Entlang jeder Kante Wᵢⱼ>0 ist danach die Quelle xᵢWᵢⱼgᵢⱼ(yⱼ) positiv. Variation der Konstanten und Induktion über die Länge eines verbindenden Pfades geben yᵢ(t)>0 für jede Stadt und jedes t>0. Dann folgt zᵢ(t)>0 aus γᵢyᵢ.

Insbesondere hat jedes zulässige Gleichgewicht mit Infektion alle Komponenten strikt positiv (den konstanten Verlauf anwenden). Das rechtfertigt alle späteren Nenner mit Stern und sämtliche Logarithmen für t>0. **V muss bei einem Randstart nicht bei t=0 definiert sein.** Man beginnt das Lyapunov-Argument zu einem beliebigen t₀>0.

### 2.4 Perron-Frobenius — richtig, Begründung fehlt im Handbeweis

Setze M=diag(r)⁻¹diag(x⁰)W. Dann M=diag(r)⁻¹N diag(r), beide Matrizen sind ähnlich. Die Nichtnegativität und Irreduzibilität geben einen rechten Perron-Vektor v>0 mit

$$
\sum_j x_i^0 W_{ij}v_j=R_0r_iv_i.
$$

Dies ist genau die benötigte Relation in § 3 Schritt 5 und § 4. Bei einer einzigen Stadt ohne Selbstansteckung (sofern man diese im Handbeweis als irreduzibel zulässt) ist M=0 und v=1 genügt für den subkritischen Fall.

## 3. R₀>1 — detaillierte Nachrechnung der Lyapunov-Konstruktion

Hier ist t in P=x+y+tz ein **konstanter positiver Gewichtungsparameter je Stadt**, keine Zeitvariable. Sterne bezeichnen ein endemisches Gleichgewicht, dessen Existenz Schritt 5 liefert. Es ist sinnvoll, Schritt 5 vor Schritt 1 anzuordnen.

Je Stadt: J*=ry*=x*F*, D=δz*>0, p=x/x*, v=y/y*, u=z/z*, π=P/P*. Ferner h(q)=q−1−ln q≥0, mit Gleichheit genau bei q=1; G(q)=$q^* h(q/q^*)$ (q* ist der positive Referenzwert). Dessen Ableitung entlang eines Verlaufs ist (1−q*/q)q'.

### 3.1 Schritt 1: Netzkopplung — richtig (§ 3, Z. 73–88)

Setze Lᵢⱼ=xᵢ*Wᵢⱼgᵢⱼ(yⱼ*), mit Zeilensumme Jᵢ*>0. L ist irreduzibel, da jeder Faktor außer W strikt positiv ist. Die zeilenstochastische Matrix P₀ mit Einträgen Lᵢⱼ/Jᵢ* hat eine positive stationäre Verteilung m. Wähle cᵢ=mᵢ/Jᵢ*. Dann βᵢⱼ=cᵢLᵢⱼ hat für jedes i gleiche Zeilen- und Spaltensumme mᵢ. Symmetrie ist nicht nötig.

Die Sättigung liefert für φᵢⱼ=gᵢⱼ(yⱼ)/gᵢⱼ(yⱼ*):

- vⱼ≥1 ⇒ 1≤φᵢⱼ≤vⱼ,
- vⱼ≤1 ⇒ vⱼ≤φᵢⱼ≤1.

Da h bis 1 fällt und danach steigt, gilt h(φᵢⱼ)≤h(vⱼ).

Direkte Ableitung der ersten beiden G-Glieder einschließlich der Infektionsterme:

$$
\begin{aligned}
V'_{xy}
&=\sum_i c_i(1-1/p_i)(\mu_{S,i}+\delta_i z_i-a_i x_i)\\
&\quad+\sum_{ij}\beta_{ij}
  (\phi_{ij}-p_i\phi_{ij}/v_i-v_i+1).
\end{aligned}
$$

Insbesondere heben sich die Terme −xF und +xF bis auf die beiden reziproken Faktoren exakt auf. Aus q≥1+ln q für q=pᵢφᵢⱼ/vᵢ ergibt sich

$$
\phi_{ij}-p_i\phi_{ij}/v_i-v_i+1
\le h(\phi_{ij})-h(v_i)-\ln p_i.
$$

Setze h(φᵢⱼ)≤h(vⱼ) ein. Wegen der Bilanz von β verschwindet die Doppelsumme der h-Differenzen. Die Zeilensumme β ist cᵢJᵢ*. Nach Hinzunahme der Ableitungen von wG(P) und κG(z) erhält man exakt die behauptete Ungleichung

$$
V'\le-\sum_i c_iE_i,
$$

mit E aus Z. 85. Dies ist eine Ungleichung, keine Gleichheit im Allgemeinen.

### 3.2 Schritt 2: Identität (1) — richtig (§ 3, Z. 90–102)

Direktes Addieren der drei ODE-Komponenten mit Gewichten (1,1,t) ergibt

$$
P'=\mu_S-\alpha x-\rho y+(\delta-te)z
=\mu_S-\rho P-(\alpha-\rho)x-fz
$$

mit α=a−tν, ρ=r−tγ, f=te−δ−tρ. Weiter

$$
z'=\gamma P-(\gamma-\nu)x-(e+t\gamma)z.
$$

Im Gleichgewicht stehen rechts jeweils null; insbesondere μS+D=J*+ax* und γP*=(γ−ν)x*+(e+tγ)z*.

Die ersten beiden Terme von E/D ergeben

$$
\begin{aligned}
&(B+1-A)\ln p-(1-1/p)(B+u-Ap)\\
&=\ln p-u+u/p+A h(p)+B h(1/p).
\end{aligned}
$$

Hier A=ax*/D, B=μS/D. Der zentrierte P-Term ist

$$
P'=-\rho P^*(\pi-1)-(\alpha-\rho)x^*(p-1)-fz^*(u-1).
$$

Damit folgt aus −w(1−1/π)P'/D

$$
R(\pi-1)^2/\pi+(1-1/\pi)[\chi(u-1)+\lambda'(p-1)].
$$

Für z ergibt sich aus der Gleichgewichtsgleichung

$$
-z'/(\gamma P^*)=(1-\xi')u-\pi+\xi'p.
$$

Mit k=κγP*/D ist auch der letzte Ableitungsterm von (1) richtig. Die Definitionen aller Koeffizienten stimmen.

ξ'p=(1−ν/γ)x/P*≤x/P*<π, weil y+tz>0. Diese Aussage erfordert keine Positivität von ξ' in Fall I.

### 3.3 Grundidentität (2) — richtig (§ 3, Z. 102–107)

Setze p=πb², also b>0. Zur unabhängigen algebraischen Kontrolle expandiere ich den letzten Term der rechten Seite:

$$
\frac{(\pi-\chi p)(u-\pi b)^2}{u\pi^2b^2}
=(1-\chi b^2)\left(\frac{u}{\pi b^2}-\frac2b+\frac{\pi}{u}\right).
$$

Zusammen mit h(1/π)+2h(1/b)+χ(1−b)² ergibt dies nach Zusammenfassen

$$
\ln p+\pi^{-1}+\chi(1+b^2)+\frac{u}{p}-\frac{\chi u}{\pi}+\frac{\pi-\chi p}{u}-3.
$$

Die linke Seite von (2) expandiert auf denselben Ausdruck. Bei 0≤χ<1 und χp<π sind alle Terme der unexpandierten rechten Seite nichtnegativ, und Gleichheit erzwingt π=b=1 und u=1. Das direkte Prüfen der numerischen Identität in Abschnitt 7 bestätigt dies zusätzlich.

### 3.4 Fall I: ν≥γ — richtig (§ 3, Z. 109–117)

Für offene Städte mit t=τ, der positiven Nullstelle von f(t)=γt²+(e−r)t−δ, gilt f=0 und

$$
(e+t\gamma)\rho=er-\delta\gamma>0.
$$

Denn er−δγ=δμI+γμR+μIμR>0 offen. Also ρ>0 und w=δγ/(er−δγ)>0; κ=δ/(e+tγ)>0.

Aus γP*=(γ−ν)x*+(e+tγ)z* folgt für s=(ν−γ)x*/((e+tγ)z*), dass 0≤s<1 und k=R=1−s=1/(1−ξ'). Bedingung (K) ist α−ρ≤0; daher λ'=−ℓ mit ℓ≥0.

Neben (2) mit χ=0 werden genau die beiden Identitäten benötigt:

$$
(1-1/\pi)(p-1)=h(p)-h(b^2)+h(1/\pi),
$$

$$
\ln p-u+u/p+(1-1/u)(u-p)
=-h(p)+(u-p)^2/(up).
$$

Beide ergeben sich durch direktes Expandieren. Zerlegt man (1) mit den Anteilen 1−s und s entsprechend, erhält man Z. 113 einschließlich aller sieben Terme und Koeffizienten:

$$
\begin{aligned}
E/D={}&(1-s-\ell)h(1/\pi)+2(1-s)h(1/b)+\ell h(b^2)\\
&+(A-s-\ell)h(p)+Bh(1/p)\\
&+s(u-p)^2/(up)+(1-s)(u-\pi b)^2/(u\pi b^2).
\end{aligned}
$$

Die empfindlichen Koeffizienten:

$$
1-s-\ell=R+\lambda'=w\mu_S/D>0.
$$

Mit den Definitionen und f=0:

$$
D(s+\ell)=\frac{\delta x^*(\nu r-a\gamma)}{(e+t\gamma)\rho}.
$$

Damit ist A≥s+ℓ äquivalent zu a(er−δγ)≥δ(νr−aγ), also zu ae≥δν. Diese letzte Ungleichung folgt aus ae−δν=μS e+νμR≥0. **Die behauptete Abschätzung ist richtig.**

Die positiven Koeffizienten von h(1/π), h(1/b) und dem letzten Quadrat erzwingen bei E=0 π=b=u=1.

Geschlossen gilt t=τ=1, ρ=f=α=0; die offene Formel für w ist dann nicht definiert. Wähle, wie der Text in Z. 117 vorsieht, w=1. P=P*=1. Mit a=ν und e=δ folgt A≥s direkt, denn

$$
\frac{\nu}{\delta}\ge\frac{\nu-\gamma}{\delta+\gamma}.
$$

Bei π=1 verschwinden die entsprechenden h-Terme, und die übrigen Quadrate ergeben weiterhin den strikten Gleichheitsfall. Kein Nennerproblem bei dieser getrennten Wahl.

### 3.5 Fall II: Wahl der Gewichte — richtig offen (§ 3, Z. 119–123)

Jetzt ν<γ. Um eine Kollision mit den Netzgewichten cᵢ zu vermeiden, nenne ich die örtliche Größe c aus dem Text hier c₀=(r−a)/(γ−ν).

(K) ist τ≤c₀, äquivalent zu c₀>0 und f(c₀)≥0, denn f hat genau eine positive Nullstelle. Stets 0<ξ'<1 und κ=D/(γP*), somit k=1. Mit

$$
H(t)=f(t)z^*-(1-\nu/\gamma)\rho(t)x^*
$$

ist H(0)=−δz*−(1−ν/γ)rx*<0.

- **IIa:** Bei H(c₀)≥0 gibt es eine Nullstelle t∈(0,c₀]. Also α−ρ=(γ−ν)(t−c₀)≤0. Wäre ρ≤0, so f≤0, t e≤δ+tρ≤δ und t≥r/γ. Das widerspricht er>δγ offen. Also ρ>0, w=D/(ρP*)>0, R=1, χ=ξ'.
- **IIb:** Bei H(c₀)<0<f(c₀) wähle t=c₀. Direkt aus H<0 folgt ρ>0, und α=ρ. Mit w=ξ'D/(f z*)>0 folgt χ=ξ', R>1.
- **IIc:** Bei H(c₀)<0=f(c₀) wähle t=c₀=τ. ρ>0 wie in Fall I, χ=λ'=0. Wähle w=(1+2P*/(tz*))D/(ρP*)>0. Dann R=1+2P*/(tz*).

**Geschlossen:** Hier c₀=1, f(1)=ρ(1)=H(1)=0. Die w-Formel von IIa wäre 0 im Nenner. Vor IIa ausdrücklich abzweigen: t=w=1, π=1, κ=D/(γP*). Die Rechnung mit (2) trägt, weil alle Faktoren 1−1/π verschwinden, auch wenn die tatsächlichen χ und R aus (1) null sind. Das ist die in Z. 136 angekündigte Behandlung. Ich werte die fehlende explizite Beschränkung der IIa–c-Gewichte auf offene Städte als Organisationslücke, nicht als Gegenbeispiel.

### 3.6 Fälle IIa/b: beide Vorzeichen von λ — richtig (§ 3, Z. 125–134)

Setze λ=χ+λ'. Wegen R≥1 und χ=ξ' ergibt sich die Untergrenze der rechten Seite von (2) plus λ(1−1/π)(p−1)+Ah(p)+Bh(1/p).

**λ<0.** Schreibe λ=−ℓ. Das ist nur in IIa möglich. Aus H(t)=0 und γP*=(γ−ν)x*+(e+tγ)z* folgen

$$
(e+t\gamma)\rho=(1-\chi)(er-\delta\gamma),
$$

denn allgemein er−δγ=(e+tγ)ρ+γ f. Aus der Definition von λ erhält man

$$
\lambda=\frac{(a-\nu r/\gamma)x^*}{\rho P^*},
\qquad
D\ell=\frac{\delta x^*(\nu r-a\gamma)}{er-\delta\gamma}.
$$

Also ist A≥ℓ wieder äquivalent zu ae≥δν. Und im Gleichgewicht

$$
\lambda=\mu_S/(\rho P^*)-1>-1,
$$

da w=D/(ρP*) und μS>0. Damit ℓ<1. Die Untergrenze wird nach der h-Identität von Fall I zu einer Summe nichtnegativer Terme mit Koeffizienten 1−ℓ vor h(1/π), 2 vor h(1/b), ℓ vor h(b²), A−ℓ vor h(p), B vor h(1/p) und den Quadraten aus (2). Der Gleichheitsfall ist strikt.

**0≤λ≤χ<1.** Aus (2) und der h-Identität, unter Weglassen von nichtnegativen Anteilen (insbesondere χ≥λ), folgt die genannte Untergrenze

$$
(1-\lambda)[h(1/\pi)+2h(1/b)]+\lambda C.
$$

Für q=πb expandiert C aus Z. 130 genau zu

$$
C=\frac{b(q^2-2q+2)}q+\frac2b+\ln b+\ln q-3.
$$

Die Differenz zur ersten behaupteten Untergrenze ist

$$
C-[b/q+1/b+\ln q-2]
=\frac{b(q-1)^2}{q}+h(1/b)\ge0.
$$

Danach gilt AM-GM: b/q+1/b≥2/√q; folglich C≥2h(1/√q)≥0. **Keine Lücke in C≥0.** Da λ<1, verlangt Gleichheit π=b=1; das nicht wegzuwerfende positive Quadrat aus (2) verlangt anschließend u=1.

### 3.7 Fall IIc: die schwierige Absorption — richtig (§ 3, Z. 136–140)

Hier sind die wirklichen Koeffizienten χ=λ'=0. Nur für die Vergleichsidentität (2) wird χ:=ξ' gesetzt. Nenne diesen Vergleichswert χ, wie im Text. Dann ist (1) mindestens die rechte Seite von (2) plus

$$
\frac{2(\pi-1)^2}{\sigma\pi}
-\frac{\chi(\pi-1)}\pi(u-p),
\qquad \sigma=tz^*/P^*\in(0,1).
$$

Denn R−1=2/σ. Aus π=(x+y+tz)/P* folgt unmittelbar

$$
\sigma u+\chi p\le\pi,
$$

weil χp=(1−ν/γ)x/P*≤x/P*. Insbesondere χb²<1, u≤π/σ, χ<1. Das Quadrat in (2) erfüllt

$$
\frac{(\pi-\chi p)(u-\pi b)^2}{u\pi^2b^2}
\ge\frac{\sigma (u-\pi b)^2}{\pi^2b^2}.
$$

Das ist die entscheidende zusätzliche Information, die die Abschätzung trägt.

**π>2.** Der zu absorbierende Term ist höchstens χ(π−1)u/π≤(π−1)/σ. Dies ist kleiner als 2(π−1)²/(σπ), weil π>2. Also bleibt sogar positiver Überschuss.

**0<π≤2.** Schreibe u−p=(u−πb)+πb(1−b). Zweimal Young, jeweils aus 2AB≤A²+B²:

$$
\frac{\chi(\pi-1)}\pi(u-\pi b)
\le \frac{\sigma(u-\pi b)^2}{\pi^2b^2}
+\frac{\chi^2 b^2(\pi-1)^2}{4\sigma},
$$

$$
\chi(\pi-1)b(1-b)
\le\chi(1-b)^2+\frac{\chi b^2(\pi-1)^2}{4}.
$$

Die ersten Quadrate deckt (2). Für die zweiten Terme reicht der Zusatz: χb²<1, χ<1 und σ<1 ergeben

$$
\frac{\chi^2b^2}{4\sigma}+\frac{\chi b^2}4
<\frac1{2\sigma}\le\frac2{\sigma\pi}.
$$

Bei π≠1 besteht daher strikter Überschuss. Die Terme h(1/π) und 2h(1/b) wurden nicht verbraucht. Im Gleichheitsfall π=b=1 verschwindet der gesamte zu absorbierende Term; das volle Quadrat der (2) erzwingt u=1. Also stimmt auch die Striktheit. Schließlich ergibt p=πb²=1 und P=P*, x=x*, z=z* auch y=y*.

### 3.8 Schritt 3: aus den Ratenordnungen folgt (K) — richtig (§ 3, Z. 142–143)

- Bei ν<γ ist c₀=1+(μI−μS)/(γ−ν)≥1. Bei t=c₀ gilt ρ=α=μS+ν(1−c₀)≤μS. Daher f(c₀)=c₀(e−ρ)−δ≥c₀(δ+μR−μS)−δ≥0. Somit (K).
- Bei ν>γ ist f(1)=μR−μI≤0, also τ≥1. Damit α−ρ=μS−μI+(ν−γ)(1−τ)≤0 bei t=τ.
- Bei ν=γ verschwindet der zweite Summand; μS≤μI reicht. Die Formulierung mit ν≥γ und μR≤μI in Z. 142 muss zusammen mit dem Sonderfall in Z. 143 gelesen werden; keine zusätzliche Voraussetzung ist nötig.
- Geschlossene Städte erfüllen (K) mit Gleichheit.

### 3.9 Schritt 5: Existenz des endemischen Gleichgewichts — richtig (§ 3, Z. 148–150)

Im Gleichgewicht gilt

$$
ax+ry-\delta z=\mu_S,\qquad ez=\nu x+\gamma y.
$$

Offen folgt durch Eliminieren von z

$$
(ae-\delta\nu)x+(er-\delta\gamma)y=\mu_S e.
$$

Also x=x⁰−Ty mit T=(er−δγ)/(ae−δν)>0. Geschlossen benutzt man x+y+z=1 und z=(νx+γy)/δ, also x=(δ−(δ+γ)y)/(δ+ν); dies ist genau das angegebene T.

Die Infektionsgleichung 0=(x⁰−Ty)F−ry löst sich auf zu

$$
\Phi_i(y)=\frac{x_i^0F_i(y)}{r_i+T_iF_i(y)}.
$$

Diese Abbildung ist stetig und komponentenweise monoton. Für y≥0 gilt 0≤Φᵢ(y)<xᵢ⁰/Tᵢ. Die Kleinsignalrechnung mit dem PF-Vektor v>0 ergibt Φ(εv)/ε→R₀v. Bei R₀>1 ist εv also für genügend kleines ε eine strikt positive Unterlösung. Die Box zwischen εv und dem Vektor x⁰/T ist invariant unter Φ. Man kann Knaster-Tarski anwenden oder direkt von εv aus iterieren: Die Folge wächst monoton, bleibt beschränkt und ihr Grenzwert ist durch Stetigkeit ein Fixpunkt.

Am Fixpunkt gilt y>0, x=x⁰−Ty>0 und z=(νx+γy)/e>0. Damit sind alle ODE-Gleichungen erfüllt. In geschlossenen Städten ist die Summe 1 nach Konstruktion. Keine Zirkelabhängigkeit vom später angenommenen Gleichgewicht.

### 3.10 Schritt 4: Konvergenz, Stabilität, Eindeutigkeit — richtig nach Ergänzung (§ 3, Z. 145–146)

Für jeden zulässigen infizierten Start ist der Zustand nach t₀>0 strikt positiv. V ist stetig und nichtnegativ, V=0 genau am Gleichgewicht. Jeder G-Term mit positiver Referenz geht bei Annäherung an null oder an unendlich gegen unendlich. Weil alle cᵢ und κᵢ positiv sind, kontrolliert V jede x-, y- und z-Komponente; die zusätzlichen P-Terme sind nichtnegativ. Also ist jede beschränkte Subniveaumenge im positiven zulässigen Raum kompakt und vom Rand getrennt.

Die Lösung bleibt ab t₀ in einer solchen Subniveaumenge, denn V'≤0. V' ist strikt negativ außerhalb des Gleichgewichts. Die ω-Limes-Menge ist nichtleer, kompakt und vorwärtsinvariant (Stetigkeit des eindeutigen globalen Flusses). V hat dort überall denselben Grenzwert. Wäre dort ein Punkt außerhalb des Gleichgewichts, müsste V längs seiner Lösung sofort strikt fallen — Widerspruch. Somit besteht die ω-Limes-Menge allein aus dem Gleichgewicht, und die gesamte Lösung konvergiert dorthin.

Für Stabilität: In einer hinreichend kleinen Kugel um das strikt positive Gleichgewicht bleiben alle Koordinaten positiv. Auf dem zulässigen Kugelrand ist das kontinuierliche V strikt positiv, hat also ein positives Minimum (falls der Rand leer ist, ist die Aussage trivial). Wähle Starts mit V kleiner als dieses Minimum. Monotonie verhindert das Verlassen der Kugel. Das beweist Lyapunov-Stabilität, nicht nur Attraktion.

Eindeutigkeit: Jedes andere zulässige infizierte Gleichgewicht wäre eine konstante Lösung, die nach dem eben gezeigten Satz gegen das erste konvergiert. Das ist unmöglich.

Die kurze Formulierung des Handbeweises ist also mathematisch zutreffend. Die obigen Begründungen sind im Text nicht ausgeschrieben; insbesondere wäre V'≤0 **allein** kein Konvergenzbeweis.

## 4. R₀≤1 — unabhängige Nachrechnung (§ 4)

Hier gibt es keine Logarithmen und die Rechnung gilt direkt am Rand.

### 4.1 Die neue Koordinate Q — richtig (Z. 154–162)

Sei v>0 wie in Abschnitt 2.4, sodass xᵢ⁰∑ⱼWᵢⱼvⱼ≤rᵢvᵢ. In diesem Abschnitt ist s nicht der s-Parameter aus Fall I.

Das Polynom P(s)=νs²+(e−a)s−δ besitzt bei ν>0 genau eine positive Nullstelle. Bei ν=0 ist e−a=δ+μR−μS>0, also s=δ/(e−a)>0. Ferner P(1)=μR−μS≥0, daher s≤1. Mit λ=a−sν ist

$$
se-\delta=s\lambda,\qquad\lambda=\mu_S+\nu(1-s)\ge0.
$$

Für ν≤γ ist
r−sγ−λ=(μI−μS)+(γ−ν)(1−s)≥0.
Für ν>γ ist λ=e−δ/s=μR−δ(1/s−1)≤μR≤μI≤r−sγ. Also G:=r−sγ−λ≥0. Offen λ>0, geschlossen s=1, λ=0.

Mit x̃=x−x⁰, z̃=z−z⁰ gilt durch Zentrieren am krankheitsfreien Gleichgewicht

$$
\begin{aligned}
Q'&=(\widetilde x+y+s\widetilde z)'\\
&=-(a-s\nu)\widetilde x-(r-s\gamma)y-(se-\delta)\widetilde z\\
&=-\lambda Q-Gy.
\end{aligned}
$$

Geschlossen ist Q=x+y+z−x⁰−z⁰=0. Weiter erhält man mit L=a+δ/s>0 die Identität

$$
\widetilde x'=-L\widetilde x+(\delta/s)(Q-y)-xF.
$$

### 4.2 Fünf Maximumsglieder — alle richtig (Z. 165–177)

Sei M das positive Maximum über alle Städte und alle fünf folgenden Ausdrücke. Aus yⱼ≤vⱼM und g(y)≤y folgt

$$
F_i(y)\le M\sum_jW_{ij}v_j\le M r_i v_i/x_i^0.
$$

**1. yᵢ/vᵢ aktiv:** Dann yᵢ=vᵢM>0. Weil K₁(x̃ᵢ+ηyᵢ)≤M, ist x̃ᵢ≤yᵢ(1/(K₁vᵢ)−η)<0. Daher yᵢ'≤(xᵢ/xᵢ⁰−1)rᵢyᵢ<0, selbst für R₀=1. Die Ableitung des Maximumsglieds hat dasselbe Vorzeichen.

**2. K₁(x̃ᵢ+ηyᵢ) aktiv:** Setze x̃=M/K₁−ηy und Q≤M/K₂ in

$$
(\widetilde x+\eta y)'=-L\widetilde x+(\delta/s)(Q-y)-\eta r y-(1-\eta)xF.
$$

Für η≤1 und η≤(δ/s)/L erhält man

$$
(\widetilde x+\eta y)'\le -LM/K_1+(\delta/s)M/K_2
+y[\eta L-\delta/s-\eta r]<0
$$

bei K₂=2K₁. Die rechte Seite ist streng negativ, weil δ/s≤L. In der Tabelle ist präzise die Ableitung des *ungewichteten* Ausdrucks abgeschätzt; Multiplikation mit K₁>0 ändert das Vorzeichen nicht.

**3. K₂Q aktiv:** Q=M/K₂>0, folglich Q'=−λQ−Gy<0, da nur eine offene Stadt dieses positive Glied haben kann.

**4. −k₁Q aktiv:** Q=−M/k₁<0. Dann (−Q)'=λQ+Gy≤−λM/k₁+GvᵢM<0 bei k₁Gvᵢ<λ. Geschlossene Städte sind wieder ausgeschlossen, weil Q=0. Falls G=0 genügt jedes positive k₁ bei λ>0.

**5. −k₂x̃ aktiv:** x̃=−M/k₂, somit 0≤x<x⁰. Daraus xF≤rvᵢM. Aus −Q≤M/k₁ und y≤vᵢM folgt

$$
(-\widetilde x)'\le -LM/k_2+
M[\delta/(s k_1)+(\delta/s)v_i+r v_i]<0
$$

bei der angegebenen Schranke für k₂.

Man kann alle Konstanten gemeinsam für die endlich vielen Städte wählen: erst ein positives η unter allen Schranken, dann K₁ mit K₁ηvᵢ>1, K₂=2K₁, dann k₁ hinreichend klein für offene Städte mit G>0, schließlich k₂ hinreichend klein. Es gibt keinen Widerspruch der Bedingungen und keine Division durch λ=0.

### 4.3 Maximum, Stabilität und Konvergenz — richtig (Z. 179–184)

Setze m(t) als Maximum aus null und den fünf Gliedern über alle Städte. Das Maximum ist stetig und lokal Lipschitz in der Zeit; seine obere rechte Dini-Ableitung ist das Maximum der Ableitungen der gerade aktiven Glieder. Ist m(t)>0, sind nach 4.2 alle diese Ableitungen strikt negativ. Bei m=0 liegt bereits der krankheitsfreie Zustand vor (siehe gleich), dessen Lösung konstant bleibt. Also ist m nicht steigend.

Die Feststellung m=0 genau am krankheitsfreien Zustand ist richtig. Mehr noch, die fünf Glieder geben ausdrücklich

$$
0\le y_i\le v_i m,\quad -m/k_2\le\widetilde x_i\le m/K_1,
\quad -m/k_1\le Q_i\le m/K_2.
$$

Weil z̃=(Q−y−x̃)/s, kontrolliert m alle Zustandskoordinaten relativ zum krankheitsfreien Gleichgewicht. Kontinuität von m am Gleichgewicht und Monotonie beweisen Stabilität direkt.

**Das neu ergänzte Schlussargument in Z. 182–184 ist korrekt.** Aus globaler Beschränktheit folgt eine nichtleere kompakte ω-Limes-Menge Ω; die Vorwärtsinvarianz folgt aus Stetigkeit des Flusses: Wenn Zustände zu Zeiten tₖ→∞ gegen S∞ konvergieren, konvergieren die Zustände zu Zeiten tₖ+T gegen die Lösung nach Zeit T ab S∞, für jedes feste T≥0.

Da m(t) monoton gegen m∞≥0 konvergiert, gilt auf Ω überall m=m∞. Wäre m∞>0, würde jede von Ω aus gestartete Lösung gemäß dem Ableitungsargument sofort m vermindern, ein Widerspruch zur Invarianz. Deshalb m∞=0; die obigen Koordinatenschranken liefern Konvergenz direkt. Das enthält R₀=1 und benötigt keine lineare exponentielle Abklingrate.

**Nichtexistenz eines endemischen Gleichgewichts bei R₀≤1:** Wenn es eines gäbe, wäre die konstante Lösung daraus eine zulässige Lösung, die nicht gegen den krankheitsfreien Zustand konvergiert. Widerspruch. Dieser letzte Satz fehlt als ausdrücklicher Schluss im Handbeweis, ist aber keine offene mathematische Frage.

### 4.4 Ohne Anfangsinfektion bei beliebigem R₀ — richtig (Z. 186)

Es ist y(t)=0 für alle Zeiten (zwingend aus der Eindeutigkeit und der invarianten Teilmenge y=0). Also F=0. Der erste Maximumsterm kann gestrichen werden. Die anderen Abschätzungen brauchen keinen PF-Vektor mehr; man kann einen beliebigen positiven v für die irrelevanten y-Schranken wählen. Alles läuft ebenso zum krankheitsfreien Zustand.

**Instabilität des krankheitsfreien Gleichgewichts bei R₀>1:** Es gibt zulässige infizierte Zustände beliebig nahe am krankheitsfreien Zustand. Beispielsweise in einer Stadt x⁰ um ein kleines ε reduzieren und y um ε erhöhen, da x⁰>0; dies ist auch in geschlossenen Städten zulässig. Solche Verläufe konvergieren zum strikt positiven endemischen Gleichgewicht, das einen festen positiven Abstand zum krankheitsfreien Zustand hat. Also verlassen sie eine feste kleine Umgebung. Damit ist Instabilität im Lyapunov-Sinn bewiesen. Diese Folgerung hätte der Text ausdrücklich angeben sollen.

## 5. Ohne (K): lokales Ergebnis (§ 5)

### 5.1 Eigenwertargument — richtig (Z. 190–197)

Hier sind alle Sterberaten strikt positiv, γ,δ>0, ν≥0; die Ratenordnungen entfallen, und gᵢⱼ ist am entsprechenden yⱼ* differenzierbar. Die übrigen Netz- und Sättigungsbedingungen bleiben in Kraft. Voraussetzung für diesen lokalen Teil ist ein endemisches Gleichgewicht (bei R₀>1 existiert es bereits durch Schritt 5 ohne (K)).

Aus der Monotonie von g und der Nichtzunahme von g(y)/y folgt bei y*>0

$$
0\le \varepsilon=y^*g'(y^*)/g(y^*)\le1.
$$

Bezeichne die absoluten komplexen Eigenvektor-Komponenten mit X,Y,Z und den Eigenwert mit Λ. Die linearisierten Gleichungen, die durch Addition der x- und y-Gleichung sowie die z-Gleichung entstehen, sind

$$
(\Lambda+a)X+(\Lambda+r)Y-\delta Z=0,\qquad
(\Lambda+e)Z=\nu X+\gamma Y.
$$

Elimination liefert X=−K(Λ)Y mit

$$
K(\Lambda)=\frac{(\Lambda+r)(\Lambda+e)-\delta\gamma}
{(\Lambda+a)(\Lambda+e)-\delta\nu}.
$$

Der Nenner ist ein Hurwitz-Polynom: a+e>0 und ae−δν>0; daher keine Nullstelle für Re Λ≥0. Die linearisierte Infektionsgleichung

$$
(\Lambda+r_i)Y_i=F_i^* X_i+x_i^*\sum_jW_{ij}g_{ij}'(y_j^*)Y_j
$$

wird nach Division durch rᵢyᵢ*=xᵢ*Fᵢ* und mit vᵢ=Yᵢ/yᵢ* genau zu Z. 193. Der Anteil von j ist Wᵢⱼgᵢⱼ(yⱼ*)/Fᵢ*, nichtnegative Gewichte mit Summe 1.

Für Λ=iω multipliziere den Zähler von K mit dem komplex konjugierten Nenner. Der Realteil des Produkts ist

$$
(er-\delta\gamma-\omega^2)(ae-\delta\nu-\omega^2)
+\omega^2(r+e)(a+e),
$$

also exakt

$$
\omega^4+\omega^2(ar+e^2+\delta\gamma+\delta\nu)
+(er-\delta\gamma)(ae-\delta\nu)>0.
$$

Alle benötigten Konstanten sind strikt positiv, auch wenn ν=0. Weil K analytisch in der rechten Halbebene samt Rand ist und gleichmäßig für |Λ|→∞ gegen 1 geht, ist Re K mittels Minimumprinzip auf hinreichend großen Halbkreisscheiben überall dort positiv. (Der Handbeweis sagt das sehr knapp, aber es ist begründet.)

Für jeden hypothetischen Eigenwert mit Re Λ≥0 hat die Klammer in Z. 193 Realteil >1, also Betrag >1. Wähle i mit |vᵢ| maximal. Dieser Maximalwert ist positiv; wären alle Y=0, würde die Elimination auch X=Z=0 geben. Die rechte Seite hat wegen εᵢⱼ≤1 und der Anteile mit Summe 1 Betrag höchstens |vᵢ|. Widerspruch.

Das linearisierte System ist daher Hurwitz. Differenzierbarkeit des Vektorfeldes am Gleichgewicht (mit Rest o(Abstand)) genügt für den üblichen lokalen exponentiellen Stabilitätsschluss. Eine globale Stabilität ohne (K) folgt daraus nicht.

### 5.2 Eindeutigkeit ohne (K) — richtig (Z. 199–200)

Für 0<θ<1 folgt g(θy)≥θg(y), also F(θy)≥θF(y). Da Tᵢ>0 und Fᵢ(y)>0 für strikt positive Infektionsvektoren, gilt

$$
\Phi_i(\theta y)\ge\frac{x_i^0\theta F_i(y)}{r_i+\theta T_iF_i(y)}
>\theta\frac{x_i^0F_i(y)}{r_i+T_iF_i(y)}=\theta\Phi_i(y).
$$

Die strikte Ungleichung gilt gerade **nicht** für y=0 oder wenn betreffendes Fᵢ=0; für die hier verglichenen infizierten Fixpunkte ist sie berechtigt, da alle Komponenten positiv sind. Für zwei solche Fixpunkte y und ŷ wähle θ=minᵢ ŷᵢ/yᵢ. Ist θ<1, führt Monotonie zu ŷ≥Φ(θy)>θy in allen Städten, im Widerspruch zur Definition des Minimums. Ist θ≥1 und y≠ŷ, dann funktioniert dieselbe Argumentation mit vertauschten Rollen.

Dies beweist Eindeutigkeit, nicht die globale Attraktion ohne (K). Die im Text formulierte allgemeine offene Frage habe ich nicht literaturhistorisch überprüft.

## 6. Wo jede Voraussetzung benutzt wird

| Voraussetzung | Genaue Verwendung |
|---|---|
| Endliche Stadtzahl | Perron-Frobenius, positive stationäre Verteilung, endlich viele globale Gewichte für Maximum, kompakte beschränkte Mengen, Maximum über Städte |
| W≥0 | Quasipositivität, Monotonie von F, g≤id in der Maximumsabschätzung, Netzgewichte |
| Irreduzibilität | PF-Vektor strikt positiv; balancierte positive Netzgewichte; Verbreitung einer einzelnen Anfangsinfektion; folglich Positivität aller endemischen Komponenten |
| γ>0 | z>0 bei y>0, Positivität r, τ-Bildung und Formeln mit γ im Nenner |
| δ>0 | x>0 in geschlossenen Städten, D>0, Wurzel τ, x⁰>0, s>0 |
| ν≥0 | Nichtnegative Randableitung von z, Vorzeichen bei ξ', (K)-Fallteilung, Wurzel s |
| μS≥0 | Nichtnegative Geburtenquelle, Invarianz; mit den anderen Ratenordnungen |
| μI≥μS | Summenschranke, c₀≥1 in (K), G≥0 im Fall ν≤γ |
| μR≥μS | Summenschranke, f(c₀)≥0, s≤1 |
| ν>γ ⇒ μR≤μI | τ≥1 für Fall I; G≥0 im Auslöschungsbeweis für ν>γ |
| μS=0 ⇒ μI=μR=0 | Aufteilung in geschlossene versus offene Städte; garantiert im offenen Zweig alle Sterberaten strikt positiv; geschlossener Beweis mit P=1 und Q=0 |
| Summe 1 in geschlossenen Städten | Invariante zulässige Menge; richtige x⁰,z⁰ und T; x(t)>0 auch bei x(0)=0; π=1 und Q=0; keine Division durch null bei offenem w |
| g(0)=0 | Invarianz der infektionsfreien Menge und deren Gleichgewicht |
| g nicht fallend | Quasipositivität, g>0 im positiven Bereich, Verhältnisabschätzung, monotone Fixpunktabbildung |
| g(y)/y nicht steigend | g≤y, Lipschitz, φ zwischen 1 und v, Subhomogenität zur Eindeutigkeit |
| Steigungsgrenzwert 1 bei null | R₀-Bildung, g≤y, Positivität g(y) und Unterlösung zur Existenz |

**Nicht bewiesen:** Dass jede dieser Voraussetzungen für die Wahrheit des Schwellensatzes notwendig ist. Gezeigt ist, wo sie in diesem Beweis eingesetzt werden. Insbesondere (K) ist für den endemischen Teil schwächer als die Ratenordnungen; daraus allein folgt keine ebenso schwache Version des Auslöschungssatzes.

### Randfälle und Definitionsbereiche

| Randfall | Urteil |
|---|---|
| Keine Geburten und keine Todesfälle | richtig, eigener geschlossener Zweig erforderlich |
| Keine Geburten, aber Todesfälle | nicht vom Satz erfasst |
| Keine Impfung, ν=0 | richtig, Fall II; in § 4 lineare Wurzelgleichung für s, kein Teilen durch ν |
| ν=γ | richtig, (K) folgt allein aus μI≥μS für diesen Schritt |
| ν>γ | richtig, Zusatzordnung μR≤μI verwendet |
| μS=μI=μR>0 | richtig, umfasst u.a. f(c₀)=0 in Fall IIc |
| Anfangs x=0, y>0 oder z>0 in einer Stadt | richtig, V erst für t>0 verwenden |
| Anfangs einige Städte ohne Infektion | richtig, strikte Positivität über Netzpfade für t>0 |
| Anfangs alle y=0 | richtig, die endemische Funktion nicht anwenden; § 4.4 |
| R₀=1 | richtig, strikte Maximumsabnahme abseits des DFE |
| γ=0 oder δ=0 | nicht vom Satz erfasst |
| Sättigungsplateau oder Knick | richtig im Hauptsatz: keine Differenzierbarkeit nötig |
| g(y)=0 bei y>0 | durch die Sättigungsannahmen ausgeschlossen |
| Division durch ρ bzw. er−δγ | offen positiv; geschlossen Null, separate Wahl notwendig |
| ln(0) | im positiven Gebiet unmöglich; am Anfangsrand nicht V auswerten |

## 7. Eigene numerische Gegenbeispielsuche

Ich habe die Repository-Skripte nicht verwendet. Stattdessen habe ich unabhängig kurze JavaScript-Programme mit deterministischem Pseudozufall geschrieben und ausgeführt. Die Zahlen sind Gleitkomma-Prüfungen, keine Beweise.

### 7.1 Endemischer Bereich

Ich habe 1.200 Netze aus je drei Städten konstruiert (36.000 positive Zustände, 108.000 örtliche Rechnungen). Verschiedene Städte konnten offen oder geschlossen sein; es gab keine Impfung, Impf- und Genesungsrate gleich, langsamere und schnellere Impfung, gleiche sowie verschiedene zulässige Sterberaten. Infektionskurven waren je Städtepaar verschieden möglich: linear, rational sättigend, exponentiell sättigend oder mit hartem Plateau.

Konstruktion: Zunächst wähle ich Raten und ein positives gewünschtes Gleichgewicht aus x*=x⁰−Ty*, z*=(νx*+γy*)/e. Dann erzeuge ich eine positive balancierte Flussmatrix B (symmetrischer Anteil plus gerichteter Dreierzyklus) und setze cᵢ=Zeilensumme(B)/Jᵢ*, Wᵢⱼ=Bᵢⱼ/(cᵢxᵢ*gᵢⱼ(yⱼ*)). So ist das gewünschte Gleichgewicht tatsächlich eines der konstruierten Systeme. Da x*<x⁰ und g(y*)≤y* gelten, folgt für den strikt positiven y*-Vektor M y*>y* komponentenweise (M aus Abschnitt 2.4); Perron-Frobenius ergibt R₀>1. Es handelt sich nicht um zufällig ausgewählte Gleichgewichte eines unabhängig gewählten W.

In diesen Netzen wurden alle Falltypen tatsächlich benutzt:

| Gewichtezweig | Anzahl Stadtparameter |
|---|---:|
| I, offen | 1.440 |
| IIa, offen | 602 |
| IIb, offen | 478 |
| IIc, offen | 360 |
| I, geschlossen | 360 |
| II, geschlossen | 360 |
| Summe | 3.600 |

Für jeden Zustand habe ich die drei ODE-Ableitungen direkt berechnet und mit der Kettenregel V' ausgewertet. Daneben habe ich E direkt aus Z. 85 sowie dessen unabhängige Darstellung (1) berechnet und (2) getestet, wo ξ'≥0. Für die geschlossen angenommenen Städte wurde die zufällige Zustandsmasse auf 1 normiert.

| Messgröße | Ergebnis |
|---|---:|
| Zustände | 36.000 |
| Verletzung E<0 oder V'>0 | 0 |
| Größter beobachteter Wert von V' | −10,867685 |
| Größter normierter Fehler von (1), Betrag der Differenz/(1+abs(E)) | 7,33·10⁻¹³ |
| Größter normierter Fehler von (2), analog | 3,48·10⁻¹⁴ |
| Größter normierter Wert von V'+ΣcᵢEᵢ | −3,85·10⁻⁵ |

Startwert des Pseudozufallsgenerators: 341192; Aktualisierung des 32-Bit-Zustands über Multiplikation mit 1664525 und Addition von 1013904223 modulo 2³². Positive Raten wurden überwiegend aus 0,1+3U gebildet, Zustandskoordinaten als exp(8(U−0,5)) vor eventueller Normierung. Dies testet breite, aber keine extremen Grenzwerte und keine sehr dünn besetzten Netze. Es wurde keine vollständige Zeitintegration durchgeführt.

### 7.2 Auslöschung einschließlich kritischer Schwelle

Weitere eigene Rechnung: 600 Netze aus je drei Städten, 24.000 Zustände, je zur Hälfte mit R₀=1 bzw. R₀=0,7. Ich konstruierte W aus positiven zeilenstochastischen Gewichten Aᵢⱼ und einem vorgegebenen v>0 durch

$$
W_{ij}=\frac{R_0 r_i v_i}{x_i^0v_j} A_{ij}.
$$

Dadurch gilt die PF-Relation exakt in der mathematischen Konstruktion. Infektion war rational gesättigt, g(y)=y/(1+0,2y). Die fünf Maximumsgewichte habe ich in der Reihenfolge des Beweises mit Sicherheitsfaktoren gewählt.

Ergebnis: keine nichtnegative Ableitung eines positiven aktiven Maximumsglieds. Der größte beobachtete Ableitungswert war −0,7634. Einschränkung: In dieser Stichprobe war fast immer K₂Q aktiv (23.992-mal, y/v und K₁(x̃+ηy) je viermal), die beiden negativen Glieder keinmal. Deshalb ist die algebraische Prüfung in § 4.2 hier wesentlich und die Stichprobe kein ausgeglichener Test aller fünf Fälle.

Zur Ergänzung einfache gezielte Zahlenbeispiele für die negativen Glieder und die infizierte Komponente (analytisch ausgerechnet):

- Eine offene Stadt: γ=δ=μS=μI=μR=1, ν=0, g(y)=y, W=2. Dann x⁰=1, z⁰=0, R₀=1, s=1, λ=1, G=0. Wähle v=1, η=1/4, K₁=8, K₂=16, k₁=1/2, k₂=1/10; alle Gewichtsbedingungen gelten.
- Bei (x,y,z)=(0,5; 0; 0) ist Q=−0,5 und das aktive Glied −k₁Q=0,25. Seine Ableitung ist −0,25.
- Bei (0,5; 0; 0,5) ist Q=0 und −k₂x̃=0,05 aktiv; x'=1 und die Ableitung des Glieds −0,1.
- Bei (0,4; 0,2; 0,4) ist Q=0, y/v=0,2 aktiv und y'=−0,24 trotz R₀=1.
- Bei (0,9; 0,1; 0,2) ist Q=0,2, K₂Q=3,2 aktiv; Ableitung −3,2.
- Für K₁(x̃+ηy) als aktives Glied: eine geschlossene Stadt mit γ=δ=ν=1, W=2, damit x⁰=z⁰=0,5 und R₀=1; dieselben Gewichte erfüllen die relevanten Bedingungen. Bei (0,8;0;0,2) ist Q=0 und K₁x̃=2,4 aktiv. x'=−0,6, Ableitung des Glieds −4,8.

### 7.3 Gegenbeispiel zur wörtlich unbeschränkten Startmenge — nicht zum eigentlichen Satz

Die Kurzformulierung „zu jedem Start mit x,y,z≥0“ (Z. 47) ist ohne Voraussetzung 3 falsch. Beispiel: eine geschlossene Stadt mit γ=δ=1, ν=0, W=2, g(y)=y, allen Sterberaten null. R₀=2. Das zulässige endemische Gleichgewicht bei Summe 1 ist (x*,y*,z*)=(1/2,1/4,1/4).

Würde man den nichtnegativen Start (x,y,z)=(1/2,3/4,3/4) mit Summe 2 zulassen, wäre er selbst ein weiteres konstantes endemisches Gleichgewicht und könnte nicht gegen das Gleichgewicht auf Summe 1 konvergieren. Direkte Prüfung: xWy=y, z=y; alle Ableitungen null. Dieser Start ist aber ausdrücklich **nicht zulässig** nach Z. 36, daher kein Gegenbeispiel zum korrekt gelesenen Hauptsatz.

**Gesamtergebnis der Gegenbeispielsuche:** weder algebraisch noch in den eigenen numerischen Tests ein Gegenbeispiel innerhalb der Voraussetzungen gefunden. Die Zahlen können kein solches Gegenbeispiel für alle Fälle ausschließen; sie unterstützen lediglich die Handrechnung.

## 8. Vergleich mit Lean: `threshold` am selben Commit

[Quelle, Z. 99–130](https://github.com/Justus42/sirs-global-stability/blob/ae923bb68ad5d930f624b680c16e4ee9d309f500/lean/Challenge.lean#L99-L130) und [Z. 185–269](https://github.com/Justus42/sirs-global-stability/blob/ae923bb68ad5d930f624b680c16e4ee9d309f500/lean/Challenge.lean#L185-L269).

| Gegenstand | SATZ.md | Lean/Challenge.lean | Urteil |
|---|---|---|---|
| Stadtmenge | beliebig viele, endlich gemeint | Fin n, n : ℕ; Z. 265–268 | richtig, Lean expliziter; n=0 triviale zusätzliche Formulierung |
| Modell | drei unabhängige Zustandskomponenten, Z. 25–27 | Unified.Params.field, Z. 251–255 | identisch |
| Raten | § 2, Z. 34–36 | Params.Valid, Z. 193–206 | identisch |
| Irreduzibilität | W≥0 irreduzibel | Matrix.IsIrreducible, Z. 194; Bedeutung im Kommentar Z. 302–305 | bei einem Knoten verlangt Mathlibs Konvention W>0; Handtext nennt die Konvention nicht |
| Sättigung | Z. 37–39, nur nichtnegative Argumente | IsSaturating, Z. 185–190 | dieselben Bedingungen auf [0,∞); zusätzlich lokal Lipschitz auf ganz ℝ |
| Zulässige Starts | Z. 36 und 47 | admissible, Z. 227–229 | gleich bei Berücksichtigung der geschlossenen Stadt; Lean klarer formuliert |
| Infektionsstart | „mit Infektion“, § 3 Schritt 4 | infected, Z. 222–223: ∃ i, yᵢ≠0 | bei Zulässigkeit gleichbedeutend mit mindestens einem yᵢ>0 |
| x⁰,z⁰ | Z. 44 | Z. 232–238 | identisch |
| R₀ | xᵢ⁰ Wᵢⱼ/rⱼ, Spektralradius | nextGen und spectralRadius ℂ, Z. 242–259 | identisch |
| Lösung | eindeutige Lösung für t≥0 | Solves, Z. 99–101; ThresholdLaw, Z. 119–121 | mathematisch gleich; Lean einseitige Ableitung bei 0 und Eindeutigkeit nur auf t≥0 |
| Stabilität | „stabil“, Beweis via V oder m | StableIn, Z. 103–108: ε–η, alle zulässigen Lösungen | gleiche Lyapunov-Stabilität, nicht bloß Attraktion |
| R₀≤1 | § 2 und § 4 | Z. 122–124 | dieselbe Aussage |
| R₀>1 | § 2 und § 3, plus Ende § 4 | Z. 125–130 | dieselbe Aussage |
| Infektionsfreier Start bei R₀>1 | nicht in der hervorgehobenen Satzaussage, aber Z. 186 bewiesen | Z. 127 explizit | Lean vollständiger in der Satzaussage, kein Widerspruch |
| Schwächere Bedingung (K) | in § 2/3 für R₀>1; § 5 weitere Resultate | hP : P.Valid in threshold | Lean threshold beansprucht diese zusätzlichen Resultate nicht |
| Explizite Lyapunov-Funktion | § 3 | separates Theorem lyapunov, Z. 271–283 | gleiche Form; nicht direkt Teil von threshold |

Zwei Präzisierungen:

1. Die zusätzliche Voraussetzung `LocallyLipschitz g` in Lean auf ganz ℝ ist als Aussage über eine beliebige bereits auf ℝ definierte g stärker als der reine Handtext auf [0,∞). Sie schränkt aber die Modellkurven auf der relevanten zulässigen Menge nicht ein: Die 1-Lipschitz-Eigenschaft wurde oben gezeigt und eine lokal Lipschitz-stetige Erweiterung, etwa über die positive Teilfunktion, ist möglich.
2. `Solves` verwendet eine Funktion ℝ→Zustandsraum mit `HasDerivWithinAt` auf der Menge t≥0. Das schreibt keine Bewegung vor t=0 vor. Die Eindeutigkeit in `ThresholdLaw` beansprucht ausdrücklich nur Übereinstimmung für t≥0. Das ist die richtige Bedeutung einer Vorwärtslösung. `StableIn` prüft die Nähe aller Lösungen mit zulässigem Start, und `ThresholdLaw` garantiert zugleich ihre Existenz und Eindeutigkeit; die Stabilität ist somit nicht nur eine leere Allaussage.

**Wichtig zum Beweisstatus:** `threshold` in diesem Challenge-File endet in Z. 269 mit `sorry`. Ich habe die Aussage gelesen, nicht einen Lean-Beweis verifiziert. Es wäre unzulässig, aus diesem File allein die Kernel-Verifikation der Theoreme abzuleiten. Der Handtext verweist auf separate Lean-Beweisdateien; sie waren nicht Gegenstand dieses Auftrags.

## 9. Abschließende Empfehlung

Nach der unabhängigen Nachrechnung würde ich den Beweis **nicht aufgrund eines gefundenen mathematischen Fehlers zurückweisen**. Besonders die neue lokale Identität (1), das Quadratzertifikat (2), die Gewichte in Fall I, die zwei Vorzeichenfälle in IIa/b, das Young-Argument in IIc und die Konvergenz bei R₀=1 bestehen diese Prüfung.

Für eine Einreichung würde ich vier kleine, inhaltlich nachvollziehbare Änderungen empfehlen:

1. Zulässige Startmenge und Lyapunov-Stabilität im Satz definieren; infektionsfreie Starts bei R₀>1 explizit aufnehmen.
2. Geschlossene Städte vor Wahl der offenen Gewichte in I und II behandeln, damit w niemals formal eine Division durch null voraussetzt.
3. Die ergänzten Standardargumente zur globalen Lösung, strikten Positivität, PF-Vektoren und ω-Limes-Menge im Handbeweis aufnehmen, und die Instabilität bzw. Nichtexistenz anderer infizierter Gleichgewichte ausdrücklich folgern.
4. „Schwächste Bedingung“ durch „eine schwächere hinreichende Bedingung für den endemischen Teil“ ersetzen, solange keine Optimalitätsaussage bewiesen ist.

Das Ergebnis ist eine eigenständige Hand- und Zahlenprüfung, keine formale Abnahme und keine Feststellung über wissenschaftliche Neuheit. Die Prüfungen im Repo und die zugrunde liegenden Lean-Beweise habe ich nicht konsultiert oder ausgeführt.
