import HigherReconstruction.LEUnit
import HigherReconstruction.PeifferCountBar

/-! The two raw signs are genuinely different. For a Taylor map F of
unsuspended degree one, the homogeneous operator Γ∘F is −F∘parity.
Products acquire no further sign. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked HHBarMap COS
open ContactDescent.Small.SelectedCells HHBarMap.DGSide
open Characteristic.Unfold COS.Back HHArityCone BarStageRestriction BarNormalizedDefect
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 75000
set_option maxRecDepth 3400
variable {k A : Type u} [Field k] {X : Live k} {g : A → ℤ}
  {m : List A → Letters k A}
variable {D : AlgebraDG k} (F : Words k A →ₗ[k] D.T)

def changePhase (g : A → ℤ) {V : Type u} [AddCommGroup V] [Module k V]
    (a : Words k A →ₗ[k] V) : Words k A →ₗ[k] V :=
  -(a.comp (parity g))

theorem changed_word (g : A → ℤ) (l : List A) :
    changePhase g F (word l) = koszulSign k (degree g l + 1) • F (word l) := by
  rw [changePhase,LinearMap.neg_apply,LinearMap.comp_apply,parity_word,map_smul,
    ← neg_smul,neg_sign]

theorem changed_grade (h : Weight D g 1 F) :
    Weight D g 1 (changePhase g F) := by
  intro l
  rw [changed_word]
  exact Submodule.smul_mem _ _ (h l)

theorem changed_q (g : A → ℤ) :
    (quadratic g F).comp (parity g) = quadratic g (changePhase g F) := by
  rw [quadratic,quadratic,conv_pre _ _ _ (parity_coal _),changePhase,
    LinearMap.neg_comp,conv_neg₁,conv_neg₂,neg_neg]

theorem changed_eqn (hm : ContactDescent.Small.Minimal g m)
    (h : F.comp (insertionBar g m) = D.d.comp F + quadratic g F) :
    (changePhase g F).comp (insertionBar g m) =
      -(D.d.comp (changePhase g F)) + quadratic g (changePhase g F) := by
  have hp : Parity g g 1 m := by
    intro l j hj
    rw [hm.grade l j hj]
  have anti : (parity g).comp (insertionBar g m) =
      -((insertionBar g m).comp (parity g)) := LinearMap.ext (Smith.insert_sign hp)
  rw [← changed_q F,changePhase,LinearMap.neg_comp,LinearMap.comp_assoc,anti,
    LinearMap.comp_neg,neg_neg,← LinearMap.comp_assoc,h,LinearMap.add_comp,
    LinearMap.comp_assoc,LinearMap.comp_neg,neg_neg]

#print axioms changePhase
#print axioms changed_word
#print axioms changed_grade
#print axioms changed_q
#print axioms changed_eqn
end HigherReconstruction.HHPrimitive.Anchor.Local
end
