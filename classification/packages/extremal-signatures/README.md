# Semnături structurale la prag pentru Tipul C

Semnătura este (număr blocuri de grad 0, număr blocuri de grad 1);
în cele trei forme fiecare incidență bloc-centru are cardinal 0 sau 1.
Legătura profil–semnătură dă (0,0), (0,1), (1,0) în această ordine:
canonic, cu bloc pendent, cu bloc izolat. Am formalizat conservarea
semnăturii la schimbarea centrelor și la reindexarea blocurilor când
sumele de incidență sunt păstrate. În aceste forme centrele sunt
identificabile în graful de intersecție prin gradul lor mai mare decât 2;
astfel semnătura distinge cele trei familii.

type_C_signature_at_threshold conectează direct verificarea pentru
s≥6 cu lista de semnături. Această teoremă are aceleași 42 de
dependențe native și aceleași 3 axiome standard ca
type_C_at_threshold_all pe baza de verificare folosită. Lema de decodare
și cea de reindexare folosesc doar cele trei axiome standard.
Nu este o clasificare a tuturor completărilor și nu presupune
corespondența cu familiile nepublicate ale echipei lui Allagan.

Reproducere: folosiți Lean 4.33.1/Mathlib 0df444a360eaa60ab8c11dca51a86af692955474
cu fișierele .olean din baza de validare anterioară în LEAN_PATH.
Compilați în ordine TypeCShape, TypeCEqualityAbove18, TypeCEqualityAll,
TypeCThresholdShape și adăugați directorul surselor la LEAN_PATH.
A se vedea audit.log pentru compilarea verificată.
