# Schwellensatz ohne Ordnung der Sterberaten: was ist zum Ergebnis aus Pull Request 102 bekannt?

Stand 22.12.2026, Claude Opus 5.6. Kein Prüfurteil. „Nicht gefunden“ heißt nicht „neu“.
Verglichen mit `verallgemeinerung/ohne-ordnung/SATZ.md` im Stand `015cd53` (Pull Request 102, Status dort: behauptet). Bezeichnungen von dort.

Zeichen: [V] Volltext gelesen, [T] Teile gelesen, [A] nur Abstract, Referat oder Suchauszug, [Z] nur aus anderen Arbeiten bekannt, [E] eigene, ungeprüfte Überlegung.

**Wichtigste Einschränkung:** Vier ältere Arbeiten, die dem Ergebnis am nächsten kommen könnten, sind **nicht im Volltext gelesen**: Hethcote und Thieme 1985, Thieme 1985, Stech und Williams 1981, Thieme und van den Driessche 1999. Von ihnen hängt ab, was an Satz 2 und an der Methode neu ist.

## 1. Antwort

| Ergebnis in PR 102 | Vorweggenommen? | Grundlage |
|---|---|---|
| **Satz 1**, R0 ≤ 1, Netz, beliebige Sterberaten | **Nicht gefunden.** Für **eine** Stadt mit δ > 0 bekannt, bei Impfung nur unterhalb einer Schranke (Tang u. a. 2017) | [V] für Tang |
| **Satz 2**, R0 > 1, Gleichgewicht stabil, Netz | **Zum Teil bekannt.** Bei gleichen Sterberaten in jeder Gruppe seit 1985 (Hethcote, Thieme). Bei verschiedenen Raten **unklar**: Thieme 1985 könnte es enthalten | [Z], [A] |
| **Satz 3**, R0 > 1, alle Verläufe unter (B), Netz | **Nicht gefunden.** Für eine Stadt ist mehr bekannt als (B): Tang u. a. 2017, bei Impfung unterhalb einer Schranke | [V] für Tang |
| Folgerung nahe der Schwelle | Nicht gefunden | |
| **Methode:** Integralbedingung oder Frequenzbereich für den Rückfluss aus der Immunität | **Idee im Grundsatz seit 1981 bekannt**, für eine Bevölkerung (Stech, Williams mit einem Satz von Londen) | [Z] |
| **Methode:** Passivität für Epidemien auf Netzen | **Bekannt**, gefunden aber nur für SIS, konkurrierende Viren und Verhaltensmodelle, nicht für die Antwort der Empfänglichen in SIRS-Netzen | [T], [Z] |

Eine fremde Lösung der ganzen Frage (mehrere Gruppen, beliebige Sterberaten, alle Verläufe) habe ich nicht gefunden.

**Vorschlag für den Text:** Den Trick nicht als neue Methode beschreiben. Tang u. a. 2017 nennen, denn für eine Stadt ist damit fast alles erledigt. Satz 2 bis zur Klärung von Thieme 1985 als „möglicherweise bekannt“ führen.

## 2. Beliebige Sterberaten

### Eine Stadt

- **Tang, Teng, Abdurahman 2017** [V, siehe `2026-12-22_volltexte-li-tang.md`]: Corollary 3.1 gibt die volle Schwelle für beliebige positive Sterberaten und Sättigung, wenn δ > 0 und ν < γ(μS + μR)/(μI + μR).
  [E] Ohne Impfung ist die Bedingung immer erfüllt. Satz 3 bringt für **eine** Stadt ohne Impfung also höchstens die Sättigung mit Knick dazu. Der Gewinn von PR 102 liegt bei den Netzen.
- **Adda, Bichara 2011**, arXiv 1112.2662 [V]: „Global stability for SIR and SIRS models with differential mortality“. Eine Bevölkerung, drei verschiedene Sterberaten, volle Schwelle. Die Geburten gleichen dort alle Todesfälle aus, die Bevölkerung bleibt konstant. Deshalb genügt ein ebenes System, und SIRS folgt durch Umbenennen aus SIR. Der Beweis ist nicht nachgerechnet.
- **Cervantes-Pérez, Ávila-Vales 2017**, arXiv 1707.06601 [T]: eine Bevölkerung, zusätzliche Todesfälle nur bei Infizierten, Bedingungen an die Ansteckungsrate.
- **Certório, Martins, La 2022**, arXiv 2204.00953 [T]: eine Bevölkerung, SIRS in Anteilen mit Todesfällen, Todesrate nur bis zu einer Schranke.
- **Thieme, van den Driessche 1999**, „Global stability in cyclic epidemic models with disease fatalities“ [Z]: eine Bevölkerung, SIRS mit Todesfällen und beliebig verteilter Dauer der Immunität. Hinreichende Bedingungen für die Konvergenz ins endemische Gleichgewicht. Zur Methode siehe Abschnitt 3.

### Mehrere Gruppen

- **Hethcote, Thieme 1985**, Math. Biosci. 75, doi 10.1016/0025-5564(85)90038-0 [A, Z]. Das Gleichgewicht mit Infektion ist eindeutig und lokal stabil, sobald die Schwelle überschritten ist.
  Laut zbMATH benutzt der Beweis Linearisierung und **Fourier-Analyse**. Ein Modell besteht aus gewöhnlichen Differentialgleichungen, ein zweites hat eine vom Infektionsalter abhängige Ansteckung.
- **Lin, So 1993** [T, frei bei Cambridge]: gibt den Satz von Hethcote und Thieme als Theorem 2.2 wieder, für SIRS mit **einer** Geburts- und Sterberate b_i je Gruppe, und beweist ihn neu. Verschiedene Sterberaten für S, I und R kommen in dieser Fassung nicht vor. Global nur für kleine Kontakte zwischen den Gruppen.
- **Thieme 1985**, „Local stability in epidemic models for heterogeneous populations“ [A]: SEIRS mit m Gruppen. Laut zbMATH dürfen die Dauer von Latenz und Immunität **und die Ausscheideraten aus E, I und R von Gruppe zu Gruppe verschieden** sein. Unter Voraussetzungen, die das Referat nicht nennt, gibt es genau ein Gleichgewicht, und es ist lokal stabil.
  **Diese Arbeit könnte Satz 2 im Kern vorwegnehmen.** Offen ist, ob Infizierte und Immune dort auch langsamer sterben dürfen als Empfängliche und ob Knicke in g erfasst sind (bei Linearisierung kaum, [E]).
- **Muroya, Enatsu, Kuniya 2013** und **Muroya, Kuniya 2014** [2014 V, 2013 nach unseren Notizen]: verlangen μS ≤ min(μI, μR) und für die globale Aussage Zusatzbedingungen.
- **Enatsu, Kuniya, Muroya 2015** [A]: Nach dem Referat hat jede Gruppe nur eine Sterberate μ_k.
- **Gatti, Como 2026**, arXiv 2604.21065 [T]: Netz ohne Geburten und Todesfälle. Lokale Stabilität für R0 > 1 und globale nur in Sonderfällen.
- **Ottaviano u. a.**, arXiv 2202.02993: siehe frühere Notizen, hier nur nach Stichworten durchsucht.
- **Earn, McCluskey 2025**, arXiv 2512.11003 [T]: beliebige Sterberaten und sehr allgemeine Verläufe nach der Infektion, aber **ohne Rückkehr zu den Empfänglichen** und nur eine Sorte Empfänglicher.

**Nicht gefunden:** ein Satz für mehrere Gruppen mit Immunitätsverlust, in dem Infizierte oder Immune ausdrücklich langsamer sterben dürfen als Empfängliche.

## 3. Passivität, Popov, Integralbedingungen, Frequenzbereich

### Der ältere Strang mit Integralgleichungen

- **Stech, Williams 1981**, J. Math. Biol. 11, 95–103, doi 10.1007/BF00275827 [Z]: SIRS in einer konstanten Bevölkerung mit beliebig verteilter Dauer der Immunität. Nach Thieme und van den Driessche benutzen sie einen Satz von Londen über Volterra-Gleichungen, um Bedingungen an die Verteilung zu finden, unter denen das endemische Gleichgewicht global stabil ist.
- **Thieme, van den Driessche 1999**, doi 10.1090/fic/021/38 [Z]: überträgt genau dieses Verfahren auf SIRS **mit Todesfällen**, durch Umschreiben in eine Gleichung für I allein.
- **Thieme, Tridane, Kuang 2008**, doi 10.1051/mmnp:2008052 [A]: nennt Stech und Williams als erste, die den dort benutzten Satz auf Epidemien anwandten.

[E] Das ist vermutlich der nächste Verwandte des Tricks in PR 102. In beiden Fällen wird die Antwort der Empfänglichen auf frühere Ansteckungen als linearer Filter behandelt, und Stabilität folgt aus einer Vorzeichenbedingung an diesen Filter. Dass der Satz von Londen eine solche Bedingung verlangt, habe ich **nicht nachgelesen**.
Unterschied nach dem, was ich sehe: Dort eine Bevölkerung, hier ein Netz, dessen Teile über die Volterra-Funktion zusammengesetzt werden.

### Passivität in der Regelungstechnik

- **She, Hale 2024**, arXiv 2412.02665 [T]: Dissipativität für zusammengesetzte SIS-Netze. Ergebnis nur für das Aussterben, kein endemisches Gleichgewicht.
- **Lee, Clark, Bushnell, Poovendran** (und mit Alomair) [Z, nur Titel im Literaturverzeichnis von She und Hale]: Passivität für konkurrierende Viren in Netzen.
- **Martins, Certório, La 2023**, arXiv 2201.10529, **Certório u. a. 2022**, arXiv 2204.00953, und **Park u. a. 2025**, arXiv 2401.15475 [T]: SIRS in einer Bevölkerung, gekoppelt mit einem Spielmodell. Passiv ist dort das **Verhaltensmodell**, nicht die Antwort der Empfänglichen.
- **Ito 2020 bis 2022**, etwa arXiv 2005.13378 [A]: Eingangs-Zustands-Stabilität für SIR. Verwandte Sprache, andere Aussage.

### Nicht gefunden

- Popov-Kriterium, Kreiskriterium, Lur'e-Systeme, Lemma von Kalman, Jakubowitsch und Popov oder integrale quadratische Bedingungen, angewandt auf ein SIR- oder SIRS-Modell.
- Passivität der Antwort „Ansteckungen → Empfängliche“ in einem SIRS-Modell, unter diesem Namen.
- Eine Verbindung einer solchen Integralbedingung mit der Volterra-Funktion und dem Netzargument bei mehreren Gruppen.

## 4. Suchweg und Lücken

- **zbMATH**, mit Referaten: epidemic mit passivity, dissipativity, Popov, circle criterion, Lurie, positive real, positive type, positive definite kernel, integral quadratic constraints, absolute stability, Nyquist, frequency domain, dazu SIRS mit multi-group, multigroup, networks und different death rates.
- **Semantic Scholar:** Arbeiten, die Stech und Williams 1981, Thieme und van den Driessche 1999, Gripenberg 1981 und Hethcote und Thieme 1985 zitieren, mit Zitatstellen. Mehrere freie Suchen scheiterten an der Abfragegrenze, darunter die zum Popov-Kriterium.
- **alphaXiv und Websuche** mit denselben Stichworten.
- **Nicht durchsucht:** MathSciNet, Google Scholar, IEEE Xplore. Gerade für die Regelungstechnik ist das eine echte Lücke.
- **Nicht lesbar von hier:** Springer, ScienceDirect, die Seite von Thieme an der Arizona State University und die Zeitschrift MMNP.

## 5. Volltexte, die nur über Justus gehen

Nach Wichtigkeit.

1. **Thieme, van den Driessche 1999:** https://math.la.asu.edu/~thieme/rev17f.pdf (Vorabfassung auf der Seite des Verfassers, dürfte frei sein).
   Zu klären: Welche Bedingung an Todesfälle, und wie nah ist das Verfahren an Abschnitt 2 von PR 102?
2. **Hethcote, Thieme 1985:** https://doi.org/10.1016/0025-5564(85)90038-0. Zu klären: Dürfen die Sterberaten verschieden sein?
3. **Thieme 1985**, „Local stability in epidemic models for heterogeneous populations“, Mathematics in Biology and Medicine, Lect. Notes Biomath. 57 (Springer 1985), 185–189. Einen Link zum Volltext habe ich nicht gefunden. Zu klären: Voraussetzungen an die Raten.
4. **Stech, Williams 1981:** https://doi.org/10.1007/BF00275827. Zu klären: Wortlaut des Satzes von Londen.
5. **Thieme, Tridane, Kuang 2008:** https://www.mmnp-journal.org/articles/mmnp/pdf/2008/07/mmnp2008715.pdf (frei). Enthält vermutlich denselben Satz und könnte Nummer 4 ersetzen.
