# XILONAI: auditul celor trei profiluri la prag

## 1. Ce a fost compilat

Lean 4.33.1 (819816b2), cu baza locală de dependențe precompilate
din lotul de validare, nu o reconstrucție curată a întregului proiect.
Fișierele .lean sunt copii ale celor verificate. Auditul include
comanda `#print axioms`. Jurnalul efectiv este audit.log.
Pentru comparație, original.log este jurnalul din arhiva corectată.
Lista de axiome pentru strictitate este identică element cu element cu
lista pentru type_C_at_threshold_all: 42 introduse de native_decide
și cele trei standard (propext, Classical.choice, Quot.sound).
Nu apare sorryAx. Numărul nu este auditul global 33.

## 2. Corespondența matematică verificată în XILONAI

Scriem s=m+2, s≥6. Luăm blocurile B_j={(j,k): 0≤k<s}, 0≤j<s,
și două culori exterioare distincte α și δ.

- (0,0,[]): centrele A={(j,0): orice j}, D={(j,1): orice j}.
  Este familia canonică disjunctă F_0 din Paper I, §3.
- (1,0,[(0,1)]): în A înlocuim (0,0) cu α; D nu se schimbă.
  Blocul B_0 atinge doar D.
- (1,1,[(0,0)]): în A înlocuim (0,0) cu α, iar în D înlocuim
  (0,1) cu δ. Blocul B_0 devine izolat.

Codificarea din SpecialDecodeCover.lean notează mai întâi numărul
culorilor exterioare din fiecare centru, apoi perechile de incidențe
diferite de (1,1), sortate. Pentru centre disjuncte, aceste date
determină familia de liste până la izomorfism: după potrivirea
blocurilor, potrivim în fiecare bloc culorile din A, din D și pe cele
neutre separat, apoi culorile exterioare. Pentru aceste profiluri,
numărul blocurilor de grad 1 / grad 0 le distinge; centrele au grad
cel puțin s−1, mai mare decât gradul oricărui bloc. Acesta este un
argument matematic de izomorfism, nu o nouă formalizare Lean.

## 3. Atingere exactă pentru toate s≥6

Cele trei instanțe satisfac ipotezele teoremelor Lean din audit.log:

| Profil | Teorema de atingere |
|---|---|
| canonic | XILONAI.Transversals.canonical_optimal |
| cu bloc pendent | XILONAI.Transversals.e1RightFamily_optimal |
| cu bloc izolat | XILONAI.Transversals.e2RightFamily_optimal |

Verificarea ipotezelor: blocurile sunt disjuncte, au cardinal s,
centrele sunt disjuncte și au cardinal s. Blocurile obișnuite conțin
câte un marcaj din fiecare centru și s−2 culori neutre. Blocul 0
conține 2, 1 sau 0 marcaje, respectiv s−2, s−1 sau s culori neutre.
Pentru cazul pendent, unica culoare a lui D în blocul 0 este (0,1);
complementele față de fiecare centru au cardinal s sau s−1 după cum
centrul nu atinge sau atinge blocul. Culorile α, δ sunt exterioare.
Putem alege direcția f=1 pentru blocul excepțional i=0 și, în
cazul canonic, f(j)=(j+1) mod s, fără puncte fixe. Aceste teoreme
oferă în fiecare caz un cover de cardinal exact U₂(s), cu fiecare
membru de cardinal s și cu fiecare mulțime minimală de atingere
conținând un membru al cover-ului. Admisibilitatea rezultă din
necesitatea întâlnirii celor s blocuri disjuncte. Instanțierea de aici
este explicată matematic, nu introdusă ca o nouă teoremă Lean.

## 4. Ce nu putem confirma

Paper I, arXiv:2612.00371v1, Teorema 3.2, confirmă explicit primul
model și pragul U₂(s). Mesajul lui Julian confirmă numărul de familii
din manuscrisul în pregătire, dar nu le dă definițiile; echivalența
exactă cu inventarul echipei lui nu poate fi certificată din acel
mesaj. De asemenea, existența unei completări optime pentru fiecare
familie nu clasifică toate completările optime până la izomorfism.
Paper I, Propoziția 3.5, arată că chiar familia canonică are în
general mai multe completări optime neizomorfe.

Sursă publică: https://arxiv.org/html/2612.00371v1#S3
