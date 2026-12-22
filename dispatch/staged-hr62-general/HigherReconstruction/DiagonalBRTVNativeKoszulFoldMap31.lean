import HigherReconstruction.DiagonalBRTVNativeKoszulFoldTotal31

/-! Exact functorial folded linear maps, on the same finite-support
carrier and with the original d and h equations checked separately. -/

noncomputable section
open scoped DirectSum
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B C : KoszulBounded31 F}
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def foldTotalMap31 (f : A ⟶ B) : foldTotalCarrier31 A →ₗ[P k I] foldTotalCarrier31 B :=
  DirectSum.toModule (P k I) ℤ _ fun i => (foldTotalIn31 B i).comp (f.val.app i)

theorem foldTotalMap_on31 (f : A ⟶ B) (i : ℤ) (x : A.base.cochain.X i) :
    foldTotalMap31 f (foldTotalIn31 A i x) = foldTotalIn31 B i (f.val.app i x) :=
  DirectSum.toModule_lof (R:=P k I) (M:=fun j : ℤ => A.base.cochain.X j)
    (φ:=fun j => (foldTotalIn31 B j).comp (f.val.app j)) i x

theorem foldTotalMap_id31 (A : KoszulBounded31 F) :
    foldTotalMap31 (𝟙 A) = LinearMap.id := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldTotalMap31 (𝟙 A) (foldTotalIn31 A i x) = foldTotalIn31 A i x
  rw [foldTotalMap_on31]
  rfl

theorem foldTotalMap_comp31 (f : A ⟶ B) (g : B ⟶ C) :
    foldTotalMap31 (f ≫ g) = (foldTotalMap31 g).comp (foldTotalMap31 f) := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldTotalMap31 (f ≫ g) (foldTotalIn31 A i x) =
    foldTotalMap31 g (foldTotalMap31 f (foldTotalIn31 A i x))
  rw [foldTotalMap_on31,foldTotalMap_on31,foldTotalMap_on31]
  exact congrArg (foldTotalIn31 C i) (hom_comp_app31 f g i x)

theorem foldTotalMap_d31 (f : A ⟶ B) :
    (foldTotalMap31 f).comp (foldTotalD31 A) = (foldTotalD31 B).comp (foldTotalMap31 f) := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldTotalMap31 f (foldTotalD31 A (foldTotalIn31 A i x)) =
    foldTotalD31 B (foldTotalMap31 f (foldTotalIn31 A i x))
  rw [foldTotalD_on31,foldTotalMap_on31,foldTotalMap_on31,foldTotalD_on31]
  exact congrArg (foldTotalIn31 B (i+1)) (f.val.comm i x).symm

theorem foldTotalMap_h31 (f : A ⟶ B) :
    (foldTotalMap31 f).comp (foldTotalH31 A) = (foldTotalH31 B).comp (foldTotalMap31 f) := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldTotalMap31 f (foldTotalH31 A (foldTotalIn31 A i x)) =
    foldTotalH31 B (foldTotalMap31 f (foldTotalIn31 A i x))
  rw [foldTotalH_on31,foldTotalMap_on31,foldTotalMap_on31,foldTotalH_on31]
  exact congrArg (foldTotalIn31 B (target i (-1))) (f.property i x)

theorem foldTotalMap_curved31 (f : A ⟶ B) :
    (foldTotalMap31 f).comp (foldTotalCurved31 A) = (foldTotalCurved31 B).comp (foldTotalMap31 f) := by
  rw [foldTotalCurved31,foldTotalCurved31,LinearMap.comp_add,LinearMap.add_comp,foldTotalMap_d31,foldTotalMap_h31]

#print axioms foldTotalMap_on31
#print axioms foldTotalMap_id31
#print axioms foldTotalMap_comp31
#print axioms foldTotalMap_d31
#print axioms foldTotalMap_h31
#print axioms foldTotalMap_curved31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
