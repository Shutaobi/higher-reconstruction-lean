import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31
import HigherReconstruction.DiagonalBRTVBoundedPerfPreimage

/-! Quasi-isomorphisms are among the actual perfect-cone generators.
The verification uses the same native zero complex, not a zero test in a
chosen target enhancement. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
universe u
variable {R : Type u} [CommRing R]

theorem nativePerfectK31_of_acyclic (C : BoundedCoh R)
    (hC : DiagonalEnriched.Acyclic C.cochain) : nativePerfectK31 R C :=
  nativePerfectK31_of_quasi_from_projective (P:=zeroComplex R) (X:=C)
    zeroComplex_strictlyPerfect (show zeroComplex R ⟶ C from zeroTo C)
    ((quasi_zeroTo_iff C).2 hC)

theorem quasiIso_le_perfectCone31 (R : Type u) [CommRing R] :
    quasiIso R ≤ perfectCone31 R :=
  fun _ _ f hf => nativePerfectK31_of_acyclic (chainCone31 f)
    ((chainCone31_acyclic_iff f).2 hf)

#print axioms nativePerfectK31_of_acyclic
#print axioms quasiIso_le_perfectCone31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
