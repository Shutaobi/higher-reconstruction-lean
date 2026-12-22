import HigherReconstruction.DiagonalBRTVNativeIntegralShiftZeroAddRows31
import HigherReconstruction.DiagonalBRTVNativePerfectIntegralShift31

/-! The actual zero and sum shift natural isomorphisms on the original
bounded chain category, both using literal degree casts. Coherence and
descent to K^b are separate; no shift instance or Dist is installed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open DiagonalTower (Chain Cochain)
universe u
variable {R : Type u} [CommRing R]

private theorem nativeIntegralShiftIso_chain_ext31 {X Y : Cochain.{u,u} R}
    {f g : Chain X Y} (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  have e : f.app = g.app := funext (fun i => LinearMap.ext (h i))
  cases f
  cases g
  cases e
  rfl

def actualNativeIntegralShiftAddObjectIso31 (A : BoundedCoh R) (r s : ℤ) :
    nativeShift31 (nativeShift31 A r) s ≅ nativeShift31 A (r+s) where
  hom := (show Chain (nativeShift31 (nativeShift31 A r) s).cochain (nativeShift31 A (r+s)).cochain from {
    app i := castComponent A (actualNativeShiftAdd_index31 i r s)
    comm i x := actualNativeShiftAdd_d31 A r s i x })
  inv := (show Chain (nativeShift31 A (r+s)).cochain (nativeShift31 (nativeShift31 A r) s).cochain from {
    app i := castComponent A (actualNativeShiftAdd_index31 i r s).symm
    comm i x := by
      let p := actualNativeShiftAdd_index31 i r s
      let q := actualNativeShiftAdd_index31 (i+1) r s
      have h := congrArg (castComponent A q.symm)
        (actualNativeShiftAdd_d31 A r s i (castComponent A p.symm x))
      simpa only [castComponent_trans, actualNativeConeShift_cast_loop31] using h.symm })
  hom_inv_id := by
    apply nativeIntegralShiftIso_chain_ext31
    intro i x
    exact (castComponent_trans A (actualNativeShiftAdd_index31 i r s)
      (actualNativeShiftAdd_index31 i r s).symm x).trans (actualNativeConeShift_cast_loop31 A _ x)
  inv_hom_id := by
    apply nativeIntegralShiftIso_chain_ext31
    intro i x
    exact (castComponent_trans A (actualNativeShiftAdd_index31 i r s).symm
      (actualNativeShiftAdd_index31 i r s) x).trans (actualNativeConeShift_cast_loop31 A _ x)

def actualNativeIntegralShiftZeroObjectIso31 (A : BoundedCoh R) :
    nativeShift31 A 0 ≅ A where
  hom := (show Chain (nativeShift31 A 0).cochain A.cochain from {
    app i := castComponent A (add_zero i)
    comm i x := actualNativeShiftZero_d31 A i x })
  inv := (show Chain A.cochain (nativeShift31 A 0).cochain from {
    app i := castComponent A (add_zero i).symm
    comm i x := by
      have h := congrArg (castComponent A (add_zero (i+1)).symm)
        (actualNativeShiftZero_d31 A i (castComponent A (add_zero i).symm x))
      simpa only [castComponent_trans, actualNativeConeShift_cast_loop31] using h.symm })
  hom_inv_id := by
    apply nativeIntegralShiftIso_chain_ext31
    intro i x
    exact (castComponent_trans A (add_zero i) (add_zero i).symm x).trans
      (actualNativeConeShift_cast_loop31 A _ x)
  inv_hom_id := by
    apply nativeIntegralShiftIso_chain_ext31
    intro i x
    exact (castComponent_trans A (add_zero i).symm (add_zero i) x).trans
      (actualNativeConeShift_cast_loop31 A _ x)

def actualNativeIntegralShiftAddNatIso31 (R : Type u) [CommRing R] (r s : ℤ) :
    nativeShiftBoundedFunctor31 R r ⋙ nativeShiftBoundedFunctor31 R s ≅
      nativeShiftBoundedFunctor31 R (r+s) :=
  NatIso.ofComponents (fun A => actualNativeIntegralShiftAddObjectIso31 A r s) (by
    intro A B f
    let F : Chain A.cochain B.cochain := f
    apply nativeIntegralShiftIso_chain_ext31
    intro i x
    exact (actualNativeConeShift_chain_cast31 F (actualNativeShiftAdd_index31 i r s) x).symm)

def actualNativeIntegralShiftZeroNatIso31 (R : Type u) [CommRing R] :
    nativeShiftBoundedFunctor31 R 0 ≅ 𝟭 (BoundedCoh R) :=
  NatIso.ofComponents (fun A => actualNativeIntegralShiftZeroObjectIso31 A) (by
    intro A B f
    let F : Chain A.cochain B.cochain := f
    apply nativeIntegralShiftIso_chain_ext31
    intro i x
    exact (actualNativeConeShift_chain_cast31 F (add_zero i) x).symm)

#print axioms actualNativeIntegralShiftAddObjectIso31
#print axioms actualNativeIntegralShiftZeroObjectIso31
#print axioms actualNativeIntegralShiftAddNatIso31
#print axioms actualNativeIntegralShiftZeroNatIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
