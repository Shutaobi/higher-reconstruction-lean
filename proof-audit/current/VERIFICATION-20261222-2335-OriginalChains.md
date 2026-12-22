# Verification, 2026-12-22 (three original-chain bridges)

Lean 4.24.0. Actual -o builds, -j1 -DwarningAsError=true, exact pinned baseline or 8819 donors and explicitly verified PaperJoins imports. All fifteen individually queried declarations depend only on standard Lean axioms.

| Module | Source SHA-256 | Object SHA-256 | Actual duration |
| --- | --- | --- | ---: |
| Sec051OriginalSyzygyQuotient | 5775c174bd8902e3303f9b14687affac1c6f7032fdd82ceedb4930cf5c4b6a3b | 3593fd8d2bd8a63d4419c75805084852335954b282b2d9383051d85b2ab2cdef | 22.03 s |
| Sec025NativeHomotopyOuter | d8a946211f4d44dd4c87c0aaa3b96f0a01662ab20cbcfbce86362841f35f0ced | 5df2493dee97ac78e16992d380f9beff14ec2490652b59644c20c616be1f08bb | 6.22 s |
| Sec081ActualE2Forward | 077ac96f3f7073f57714fb404670206394ac8e617b20efe8aec75e25b21e3472 | f950b94b89f913d1c9062a90cc822019c3ff49432e94807b7217deb7f43149c7 | 51.44 s |

All actual exit codes are zero. The first compares the tensor evaluation kernel with the quotient of Hom into an actual finite-free-cover syzygy by finite-free factorizations (including naturality); the second calculates both outer terms of the native homotopy on a nonempty word; the third constructs the forward map for the original marked bivalent D5 column with the given presentation. They do not assert the remaining full H^-1 bimodule/geometry, inner Hochschild slots, or the inverse of the D5 forward map.
