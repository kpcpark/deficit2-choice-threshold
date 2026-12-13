# Optional arithmetic cross-checks

These are two Python standard-library implementations of the exact rational
large-parameter margin tables discussed in the manuscript. They are not a
substitute for the main Lean proof or the review audit.

```sh
python3 certificat_tip_C.py > primary-check.json
python3 replay_bernstein.py > bernstein-check.json
cmp primary-check.json certificat_tip_C.json
cmp bernstein-check.json replay_bernstein.json
```
