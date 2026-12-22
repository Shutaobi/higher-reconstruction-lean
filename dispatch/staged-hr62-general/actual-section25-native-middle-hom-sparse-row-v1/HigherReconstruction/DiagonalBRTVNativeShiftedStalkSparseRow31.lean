import HigherReconstruction.DiagonalBRTVNativeSparseChainNullRow31
import HigherReconstruction.DiagonalBRTVNativeStalkSuccessiveShiftIso31
import HigherReconstruction.DiagonalBRTVNativeKbQAcFactor

/-! On exactly P[r] there is only the degree -r row. A factorization of
that row on the given source quasi roof is sufficient for the original
first-derived arrow to be zero. This does not assert that factorization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
open SYStalk.StalkBounded
open NativeHomotopy (NativeHomotopic qAc_eq_of_nativeHomotopy)
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeShiftedStalkSparse31 (P : Coh R) (r i : ℤ) (hi : i ≠ -r) :
    Subsingleton ((nativeShift31 (object P) r).cochain.X i) :=
  SYStalk.StalkComplex.nonzero_degree_trivial P (i+r) (by omega)

theorem actualNativeShiftedStalk_nativeNull_iff_rowBoundary31 (P : Coh R)
    {U : BoundedCoh R} (r : ℤ) (g : U ⟶ nativeShift31 (object P) r) :
    NativeHomotopic (A:=U) (B:=nativeShift31 (object P) r) g
      (actualNativeConePredZeroChain31 U (nativeShift31 (object P) r)) ↔
    ActualNativeSparseChainRowBoundary31 g (-r) :=
  actualNativeSparseChain_nativeNull_iff_rowBoundary31 g (-r) (actualNativeShiftedStalkSparse31 P r)

private theorem actualNativeShiftedStalkSparse_chainExt31 {A B : Cochain.{u,u} R}
    {f g : Chain A B} (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  have e : f.app = g.app := funext (fun i => LinearMap.ext (h i))
  cases f
  cases g
  cases e
  rfl

theorem actualNativeQAcShiftedStalk_zero_of_sourceRowBoundary31
    (P : Coh R) {M U : BoundedCoh R} (r : ℤ)
    (p : U ⟶ M) (hp : (quasiIso R) p)
    (g : U ⟶ nativeShift31 (object P) r)
    (x : (qAc R).obj M ⟶ (qAc R).obj (nativeShift31 (object P) r))
    (hx : (qAc R).map p ≫ x = (qAc R).map g)
    (hb : ActualNativeSparseChainRowBoundary31 g (-r)) :
    x = (qAc R).map (actualNativeConePredZeroChain31 M (nativeShift31 (object P) r)) := by
  let Y := nativeShift31 (object P) r
  have hg : (qAc R).map g = (qAc R).map (actualNativeConePredZeroChain31 U Y) :=
    qAc_eq_of_nativeHomotopy ((actualNativeShiftedStalk_nativeNull_iff_rowBoundary31 P r g).mpr hb)
  have hz : p ≫ actualNativeConePredZeroChain31 M Y = actualNativeConePredZeroChain31 U Y := by
    apply actualNativeShiftedStalkSparse_chainExt31
    intro i y
    rfl
  letI : IsIso ((qAc R).map p) := qAc_inverts p hp
  apply (cancel_epi ((qAc R).map p)).mp
  rw [hx,hg,← CategoryTheory.Functor.map_comp,hz]

#print axioms actualNativeShiftedStalkSparse31
#print axioms actualNativeShiftedStalk_nativeNull_iff_rowBoundary31
#print axioms actualNativeQAcShiftedStalk_zero_of_sourceRowBoundary31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
