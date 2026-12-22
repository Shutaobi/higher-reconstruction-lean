import HigherReconstruction.DiagonalBRTVNativeKoszulFoldMap31

/-! Fold a native homogeneous map of any integer degree on the actual
finite-support carrier. Each component is the original indexed linear
map, and composition uses the original dependent degree transport. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B C : KoszulBounded31 F}
set_option maxHeartbeats 900000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def foldGradedMap31 {p : ℤ} (g : Homogeneous A.base B.base p) :
    foldTotalCarrier31 A →ₗ[P k I] foldTotalCarrier31 B :=
  DirectSum.toModule (P k I) ℤ _ fun i => (foldTotalIn31 B (target i p)).comp (g i)

theorem foldGradedMap_on31 {p : ℤ} (g : Homogeneous A.base B.base p)
    (i : ℤ) (x : A.base.cochain.X i) :
    foldGradedMap31 g (foldTotalIn31 A i x) = foldTotalIn31 B (target i p) (g i x) :=
  DirectSum.toModule_lof (R:=P k I) (M:=fun i : ℤ => A.base.cochain.X i)
    (φ:=fun i => (foldTotalIn31 B (target i p)).comp (g i)) i x

theorem foldGradedMap_comp31 {p q : ℤ}
    (g : Homogeneous B.base C.base q) (f : Homogeneous A.base B.base p) :
    foldGradedMap31 (compose g f) = (foldGradedMap31 g).comp (foldGradedMap31 f) := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldGradedMap31 (compose g f) (foldTotalIn31 A i x) =
    foldGradedMap31 g (foldGradedMap31 f (foldTotalIn31 A i x))
  rw [foldGradedMap_on31,foldGradedMap_on31,foldGradedMap_on31,compose_eval]
  exact foldTotalIn_cast31 C (compDegree i p q) (g (target i p) (f i x))

theorem foldGradedMap_id31 (A : KoszulBounded31 F) :
    foldGradedMap31 (idHom A.base) = LinearMap.id := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldGradedMap31 (idHom A.base) (foldTotalIn31 A i x) = foldTotalIn31 A i x
  rw [foldGradedMap_on31]
  rfl

theorem foldGradedMap_dg_zero31 (f : A ⟶ B) :
    foldGradedMap31 (show Homogeneous A.base B.base 0 from f.val.app) = foldTotalMap31 f := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldGradedMap31 (show Homogeneous A.base B.base 0 from f.val.app) (foldTotalIn31 A i x) =
    foldTotalMap31 f (foldTotalIn31 A i x)
  rw [foldGradedMap_on31,foldTotalMap_on31]
  rfl

#print axioms foldGradedMap_on31
#print axioms foldGradedMap_comp31
#print axioms foldGradedMap_id31
#print axioms foldGradedMap_dg_zero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
