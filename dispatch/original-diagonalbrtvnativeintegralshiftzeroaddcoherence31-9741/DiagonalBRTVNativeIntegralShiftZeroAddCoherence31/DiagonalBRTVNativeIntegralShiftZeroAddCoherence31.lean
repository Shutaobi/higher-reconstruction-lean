import HigherReconstruction.DiagonalBRTVNativeIntegralShiftZeroAddNatIso31

/-! Unit and associativity of the actual integral degree comparisons.
Each path in a coherence diagram is the same single index change
on the original cochain. These are identities of the actual bounded
chain maps, not only equalities in cohomology. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open DiagonalTower (Chain Cochain)
universe u
variable {R : Type u} [CommRing R]

private theorem nativeIntegralShiftCoherence_chain_ext31 {X Y : Cochain.{u,u} R}
    {f g : Chain X Y} (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  have e : f.app = g.app := funext (fun i => LinearMap.ext (h i))
  cases f
  cases g
  cases e
  rfl

theorem actualNativeIntegralShift_param_hom_row31 (A : BoundedCoh R)
    {r s : ℤ} (h : r = s) (i : ℤ) (x : A.cochain.X (i+r)) :
    (show Chain (nativeShift31 A r).cochain (nativeShift31 A s).cochain from
      eqToHom (congrArg (nativeShift31 A) h)).app i x =
        castComponent A (congrArg (fun t : ℤ => i+t) h) x := by
  cases h
  rfl

theorem actualNativeIntegralShiftAdd_zeroLeft31 (A : BoundedCoh R) (r : ℤ) :
    (actualNativeIntegralShiftAddObjectIso31 A 0 r).hom ≫
        eqToHom (congrArg (nativeShift31 A) (zero_add r)) =
      (nativeShiftBoundedFunctor31 R r).map (actualNativeIntegralShiftZeroObjectIso31 A).hom := by
  apply nativeIntegralShiftCoherence_chain_ext31
  intro i x
  change (show Chain (nativeShift31 A (0+r)).cochain (nativeShift31 A r).cochain from
    eqToHom (congrArg (nativeShift31 A) (zero_add r))).app i
        (castComponent A (actualNativeShiftAdd_index31 i 0 r) x) =
      castComponent A (add_zero (i+r)) x
  rw [actualNativeIntegralShift_param_hom_row31 A (zero_add r) i, castComponent_trans]

theorem actualNativeIntegralShiftAdd_zeroRight31 (A : BoundedCoh R) (r : ℤ) :
    (actualNativeIntegralShiftAddObjectIso31 A r 0).hom ≫
        eqToHom (congrArg (nativeShift31 A) (add_zero r)) =
      (actualNativeIntegralShiftZeroObjectIso31 (nativeShift31 A r)).hom := by
  apply nativeIntegralShiftCoherence_chain_ext31
  intro i x
  change (show Chain (nativeShift31 A (r+0)).cochain (nativeShift31 A r).cochain from
    eqToHom (congrArg (nativeShift31 A) (add_zero r))).app i
        (castComponent A (actualNativeShiftAdd_index31 i r 0) x) =
      castComponent (nativeShift31 A r) (add_zero i) x
  rw [actualNativeIntegralShift_param_hom_row31 A (add_zero r) i,
    castComponent_trans, nativeShift31_cast]

theorem actualNativeIntegralShiftAdd_assoc31 (A : BoundedCoh R) (r s t : ℤ) :
    (nativeShiftBoundedFunctor31 R t).map (actualNativeIntegralShiftAddObjectIso31 A r s).hom ≫
      (actualNativeIntegralShiftAddObjectIso31 A (r+s) t).hom ≫
      eqToHom (congrArg (nativeShift31 A) (add_assoc r s t)) =
    (actualNativeIntegralShiftAddObjectIso31 (nativeShift31 A r) s t).hom ≫
      (actualNativeIntegralShiftAddObjectIso31 A r (s+t)).hom := by
  apply nativeIntegralShiftCoherence_chain_ext31
  intro i x
  change (show Chain (nativeShift31 A ((r+s)+t)).cochain
    (nativeShift31 A (r+(s+t))).cochain from
    eqToHom (congrArg (nativeShift31 A) (add_assoc r s t))).app i
      (castComponent A (actualNativeShiftAdd_index31 i (r+s) t)
        (castComponent A (actualNativeShiftAdd_index31 (i+t) r s) x)) =
    castComponent A (actualNativeShiftAdd_index31 i r (s+t))
      (castComponent (nativeShift31 A r) (actualNativeShiftAdd_index31 i s t) x)
  rw [actualNativeIntegralShift_param_hom_row31 A (add_assoc r s t) i, nativeShift31_cast]
  simp only [castComponent_trans]

#print axioms actualNativeIntegralShift_param_hom_row31
#print axioms actualNativeIntegralShiftAdd_zeroLeft31
#print axioms actualNativeIntegralShiftAdd_zeroRight31
#print axioms actualNativeIntegralShiftAdd_assoc31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
