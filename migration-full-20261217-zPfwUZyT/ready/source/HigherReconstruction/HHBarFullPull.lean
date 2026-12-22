import HigherReconstruction.HHBarSimple
import HigherReconstruction.HHBarNormalization

/-!
# §4: normalization commutes with genuine Taylor pullback

The square on cohomology uses the actual cochains φ ↦ φ ∘ B(g).
Thus the comparison also proves quasi-isomorphism for the unnormalized
Hochschild complexes with arbitrary bimodule coefficients.
-/

namespace HigherReconstruction.HHBarMap.Normalization
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open scoped TensorProduct

variable {k A R V : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V] (M : Model k A R) (D : Actions k R V)


open HigherReconstruction.HHArityCone
variable {M} {B : Type*} {N : Model k B R} (t : Transition M N)

theorem pull_mem_full {p : ℤ} {φ : C k B V} (h : φ ∈ raw N V p) :
    φ.comp (expand t.f) ∈ raw M V p := by
  apply (mem_raw M).mpr
  intro w hw
  exact linear_kill φ (P := fun z => degree N.g z = degree M.g w)
    (fun z hz => (mem_raw N).mp h z (by rwa [hz]))
    (expand_word_grade t.f M.g N.g t.grade w)

noncomputable def fullPull (p : ℤ) : raw N V p →ₗ[k] raw M V p :=
  (LinearMap.lcomp k V (expand t.f)).restrict (fun _ h => pull_mem_full t h)

noncomputable def fullChain : (full N D).Hom (full M D) where
  app p := fullPull t p
  comm _ φ := Subtype.ext (delta_pull M N D t.grade t.id0 t.amap φ.val).symm

theorem incl_natural (p : ℤ) (x : (linearBar N D).H p) :
    (fullChain D t).onH p ((incl N D).onH p x) =
      (incl M D).onH p ((t.linearPullback D).onH p x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ x => rfl

theorem comparison_natural (r : ℤ) (x : (linearBar N D).H (r-1)) :
    (fullChain D t).onH (r-1) (comparison N D r x) =
      comparison M D r ((t.linearPullback D).onH (r-1) x) :=
  incl_natural D t (r-1) x

noncomputable def fullComparison (minimal : M.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap))) (r : ℤ) :
    (full N D).H (r-1) ≃ₗ[k] (full M D).H (r-1) :=
  (comparison N D r).symm.trans
    ((t.linearComparison D minimal (unaryQuasi t minimal qi) (r-1)).trans (comparison M D r))

theorem fullComparison_apply (minimal : M.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap))) (r : ℤ)
    (x : (full N D).H (r-1)) :
    fullComparison D t minimal qi r x = (fullChain D t).onH (r-1) x := by
  obtain ⟨z,rfl⟩ := (comparison N D r).surjective x
  rw [fullComparison,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  exact (comparison_natural D t r z).symm

theorem full_bijective (minimal : M.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap))) (r : ℤ) :
    Function.Bijective ((fullChain D t).onH (r-1)) := by
  have e : ⇑((fullChain D t).onH (r-1)) = ⇑(fullComparison D t minimal qi r) :=
    funext (fun x => (fullComparison_apply D t minimal qi r x).symm)
  rw [e]
  exact (fullComparison D t minimal qi r).bijective

#print axioms comparison_natural
#print axioms full_bijective
end HigherReconstruction.HHBarMap.Normalization

