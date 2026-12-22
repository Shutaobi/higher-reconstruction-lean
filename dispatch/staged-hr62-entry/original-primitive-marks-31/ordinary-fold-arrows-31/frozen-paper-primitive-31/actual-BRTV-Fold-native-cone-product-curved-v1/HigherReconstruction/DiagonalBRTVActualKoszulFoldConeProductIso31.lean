import HigherReconstruction.DiagonalBRTVActualKoszulFoldConeProduct31

/-! The actual cone carrier reindex is a two-sided linear isomorphism. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B : KoszulBounded31 F} (f : A ⟶ B)

theorem foldKoszulConeInA_same31 (i : ℤ) (x : A.base.cochain.X (i+1)) :
    foldKoszulConeInA31 f (foldTotalIn31 A (i+1) x) = foldTotalIn31 (nativeKoszulCone31 f) i (0,x) := by
  rw [foldKoszulConeInA_on31]
  have e : (i+1)-1=i := by omega
  rw [← foldTotalIn_cast31 (nativeKoszulCone31 f) e
    (0,castComponent A.base (foldKoszulConeAIndex31 (i+1)) x)]
  apply congrArg (foldTotalIn31 (nativeKoszulCone31 f) i)
  change castComponent (nativeKoszulConeBase31 f) e
    (0,castComponent A.base (foldKoszulConeAIndex31 (i+1)) x) = (0,x)
  rw [nativeKoszulCone_cast31]
  apply Prod.ext
  · exact map_zero _
  · rw [nativeShift31_cast,castComponent_trans]
    rfl

theorem foldKoszulConeIn_out31 :
    (foldKoszulConeIn31 f).comp (foldKoszulConeOut31 f) = LinearMap.id := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldKoszulConeIn31 f (foldKoszulConeOut31 f (foldTotalIn31 (nativeKoszulCone31 f) i x)) =
    foldTotalIn31 (nativeKoszulCone31 f) i x
  rw [foldKoszulConeOut_on31]
  change foldKoszulConeInB31 f (foldTotalIn31 B i x.1) +
    foldKoszulConeInA31 f (foldTotalIn31 A (i+1) x.2) = foldTotalIn31 (nativeKoszulCone31 f) i x
  rw [foldKoszulConeInB_on31,foldKoszulConeInA_same31,← map_add]
  exact congrArg (foldTotalIn31 (nativeKoszulCone31 f) i) (Prod.ext (add_zero _) (zero_add _))

def foldKoszulConeProductIso31 :
    foldTotalCarrier31 (nativeKoszulCone31 f) ≃ₗ[P k I] (foldTotalCarrier31 B × foldTotalCarrier31 A) where
  toLinearMap := foldKoszulConeOut31 f
  invFun := foldKoszulConeIn31 f
  left_inv x := LinearMap.congr_fun (foldKoszulConeIn_out31 f) x
  right_inv := foldKoszulConeOut_in31 f

#print axioms foldKoszulConeInA_same31
#print axioms foldKoszulConeIn_out31
#print axioms foldKoszulConeProductIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
