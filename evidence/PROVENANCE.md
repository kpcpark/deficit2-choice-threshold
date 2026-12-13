# Frozen source and audit provenance

The source in lean/ is the audited 294-module baseline with the cumulative
Horner-72 source patch applied. The Lean source checksum manifest is that
of the reduced release. Earlier snapshots are not required to reproduce
this package.

Prior baseline archive SHA-256:
`aeeb7fd17ec0ce33e4aba9363671e5a72b8dbedffe1826cd852e0823c3b2be17`

Prior cumulative patch archive SHA-256:
`e2270b00a84bf1799c93da19191a766d22fc937bb05362e0af79fc1485b546ba`

`recompile-and-review.log` is the recorded internal replay of the affected
module closure and final three-entry audit for this exact source version.
`baseline-108-review.log` is earlier evidence for the baseline, provided
only to distinguish the two trust inventories. It is not the expected
output for the frozen release.
