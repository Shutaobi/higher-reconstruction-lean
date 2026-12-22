import HigherReconstruction.DiagonalBRTVActualKoszulGoodTruncQuasi31
import HigherReconstruction.DiagonalBRTVSYStalkStalkComplex

/-! An actual degree-zero stalk quasi gives the actual acyclicity
criterion below zero. As a result the existing good lower truncation
map of the same roof target is a quasi-isomorphism. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk
open DiagonalTower DiagonalEnriched
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeStalkRoofTarget_below31 {N : Coh R} {D : Cochain.{u,u} R}
    (s : Chain (StalkComplex.single N) D) (hs : Quasi s)
    (i : ℤ) (hi : i < 0) (z : D.X i) (hz : D.d i z = 0) :
    z ∈ boundaries D i := by
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1, by omega⟩
  obtain ⟨y, _, v, hv⟩ := hs.lift j z hz
  have hy : y = 0 := @Subsingleton.elim _
    (StalkComplex.nonzero_degree_trivial N (j+1) (ne_of_lt hi)) y 0
  exact (boundary_at (D:=D) (n:=j) z).2
    ⟨v, by simpa only [hy, map_zero, zero_add] using hv⟩

theorem actualNativeStalkRoofTruncQuasi31 {N : Coh R} {D : Cochain.{u,u} R}
    (s : Chain (StalkComplex.single N) D) (hs : Quasi s) :
    Quasi (nativeGoodTruncProj31 D 0) :=
  nativeGoodTruncProj_quasi31 D 0 (actualNativeStalkRoofTarget_below31 s hs)

#print axioms actualNativeStalkRoofTarget_below31
#print axioms actualNativeStalkRoofTruncQuasi31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk
