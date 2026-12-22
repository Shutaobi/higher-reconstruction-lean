import HigherReconstruction.DiagonalBRTVNativeChainConeShiftRows31

/-! Chain-level inverse, not just an equality in the first or second
quotient. The inverse uses exactly the same signed two-slot equivalence. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u
variable {R : Type u} [CommRing R]

private theorem actualNativeConeShift_chain_ext31 {X Y : Cochain.{u,u} R}
    {p q : Chain X Y} (h : ∀ i x, p.app i x = q.app i x) : p = q := by
  have e : p.app = q.app := funext (fun i => LinearMap.ext (h i))
  cases p
  cases q
  cases e
  rfl

def actualNativeChainConeShiftIso31 {A B : BoundedCoh R} (f : A ⟶ B) (r : ℤ) :
    chainCone31 (actualNativeConeShiftMap31 f r) ≅ nativeShift31 (chainCone31 f) r where
  hom := (show Chain (chainCone31 (actualNativeConeShiftMap31 f r)).cochain
      (nativeShift31 (chainCone31 f) r).cochain from {
    app i := (actualNativeChainConeShiftGradeIso31 f r i).toLinearMap
    comm := actualNativeChainConeShiftGrade_comm31 f r })
  inv := (show Chain (nativeShift31 (chainCone31 f) r).cochain
      (chainCone31 (actualNativeConeShiftMap31 f r)).cochain from {
    app i := (actualNativeChainConeShiftGradeIso31 f r i).symm.toLinearMap
    comm i y := by
      apply (actualNativeChainConeShiftGradeIso31 f r (i+1)).injective
      change actualNativeChainConeShiftGradeIso31 f r (i+1)
          ((chainCone31 (actualNativeConeShiftMap31 f r)).cochain.d i
            ((actualNativeChainConeShiftGradeIso31 f r i).symm y)) =
        actualNativeChainConeShiftGradeIso31 f r (i+1)
          ((actualNativeChainConeShiftGradeIso31 f r (i+1)).symm
            ((nativeShift31 (chainCone31 f) r).cochain.d i y))
      rw [← actualNativeChainConeShiftGrade_comm31 f r i]
      simp only [LinearEquiv.apply_symm_apply] })
  hom_inv_id := by
    apply actualNativeConeShift_chain_ext31
    intro i x
    exact (actualNativeChainConeShiftGradeIso31 f r i).symm_apply_apply x
  inv_hom_id := by
    apply actualNativeConeShift_chain_ext31
    intro i x
    exact (actualNativeChainConeShiftGradeIso31 f r i).apply_symm_apply x

theorem actualNativeChainConeShiftIso_hom_app31 {A B : BoundedCoh R} (f : A ⟶ B)
    (r i : ℤ) (b : B.cochain.X (i+r)) (a : A.cochain.X ((i+1)+r)) :
    (show Chain (chainCone31 (actualNativeConeShiftMap31 f r)).cochain
      (nativeShift31 (chainCone31 f) r).cochain from
      (actualNativeChainConeShiftIso31 f r).hom).app i (b,a) =
        (b, degreeSign R r • castComponent A (actualNativeConeShiftIndex31 i r).symm a) :=
  actualNativeChainConeShiftGradeIso_apply31 f r i b a

#print axioms actualNativeChainConeShiftIso31
#print axioms actualNativeChainConeShiftIso_hom_app31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
