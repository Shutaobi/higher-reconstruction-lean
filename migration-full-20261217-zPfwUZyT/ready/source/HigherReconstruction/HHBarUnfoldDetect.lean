import HigherReconstruction.HHBarUnfoldExpand
import HigherReconstruction.HHBarUnfoldInsert
import HigherReconstruction.HHBarCharSquare
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! Recovering a full identity from the signed collapse requires both fixed
degree at the cogenerators and a coproduct law. The collapse on arbitrary words
is not assumed injective. -/

theorem grade_core {x : Words k A} (hx : x ∈ Homogeneous k g i) :
    ∀ a ∈ (corestrict x).support, g a = i := by
  intro a ha
  have nz := Finsupp.mem_support_iff.mp ha
  rw [corestrict_coeff, coeff_eval] at nz
  have e : degree g [a] = i :=
    (Finsupp.mem_supported k _).mp hx (Finsupp.mem_support_iff.mpr nz)
  simpa [degree] using e

theorem core_eq {x y : Words k (A × ℤ)} (hx : x ∈ Homogeneous k (wt d g) i)
    (hy : y ∈ Homogeneous k (wt d g) i)
    (e : collapse d g x = collapse d g y) : corestrict x = corestrict y := by
  apply forget_inj d g i (grade_core hx) (grade_core hy)
  rw [collapse_corestrict d g, collapse_corestrict d g, e]

theorem coal_eq {F G : Words k A →ₗ[k] Words k B} (hf : Coal F) (hg : Coal G)
    (f₀ : F 1 = 1) (g₀ : G 1 = 1) (e : ∀ w, corestrict (F (word w)) =
      corestrict (G (word w))) : F = G := by
  have rel : Relative F G (F-G) := by
    have et : TensorProduct.map (F-G) F + TensorProduct.map G (F-G) =
        TensorProduct.map F F - TensorProduct.map G G := by
      apply TensorProduct.ext'
      intro x y
      simp only [LinearMap.add_apply, LinearMap.sub_apply, TensorProduct.map_tmul,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel
    rw [Relative, et, LinearMap.comp_sub, LinearMap.sub_comp, hf, hg]
  apply sub_eq_zero.mp
  apply rel.detect f₀ g₀
  apply ext_word
  intro w
  rw [LinearMap.comp_apply, LinearMap.sub_apply, map_sub, e, sub_self, LinearMap.zero_apply]

variable {f : List A → Letters k B} {m : List A → Letters k A}

theorem Parity.expand_grade (hf : Parity g h 0 f) (d : Bool)
    {x : Words k (A × ℤ)} (hx : x ∈ Homogeneous k (wt d g) i) :
    expand (lift d g h 0 f) x ∈ Homogeneous k (wt d h) i := by
  apply map_mem_of_single
  intro w hw
  have e : degree (wt d g) (FreeMonoid.toList w) = i := (Finsupp.mem_supported k _).mp hx hw
  rw [← e]
  exact expand_word_grade _ _ _ (hf.grade d) (FreeMonoid.toList w)

private theorem list_mem {V : Type*} [AddCommGroup V] [Module k V] (U : Submodule k V)
    (l : List V) (h : ∀ x ∈ l, x ∈ U) : l.sum ∈ U := by
  induction l with
  | nil => exact U.zero_mem
  | cons a l ih =>
    exact U.add_mem (h _ List.mem_cons_self) (ih fun x hx => h _ (List.mem_cons_of_mem _ hx))

theorem Parity.form (hm : Parity g g 1 m) (d : Bool) :
    Form (wt d g) 1 (insertionBar (wt d g) (lift d g g 1 m)) := by
  constructor
  · intro w
    rw [insertionBar_word]
    apply list_mem
    intro v hv
    obtain ⟨⟨l,b,r⟩,mem,rfl⟩ := List.mem_map.mp hv
    obtain ⟨e,_⟩ := mem_insertionSites.mp mem
    subst w
    rw [degree_append, degree_append, show degree (wt d g) l + degree (wt d g) b +
      degree (wt d g) r + 1 = degree (wt d g) l + (degree (wt d g) b + 1) + degree (wt d g) r
        by omega]
    exact Submodule.smul_mem _ _ (grade_mul (grade_mul (word_grade _ l)
      (letter_grade (fun a ha => (hm.support d b a ha).1))) (word_grade _ r))
  · rw [signOp, show (fun a => 1 * wt d g a) = wt d g by funext a; rw [one_mul]]
    exact insertion_odd _ _

#print axioms core_eq
#print axioms coal_eq
#print axioms Parity.form
end HigherReconstruction.Characteristic.Unfold
