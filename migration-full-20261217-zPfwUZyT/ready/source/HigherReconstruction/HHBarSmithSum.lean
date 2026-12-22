import HigherReconstruction.HHBarSmithProject
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! Taylor versions use exactly the insertion sites of Smith (2), (4)
and all ordered, nonempty consecutive blocks on the right-hand side of (4).
Here taylor is k-linear evaluation of the indicated array on the word. -/

namespace Smith

theorem adjust_taylor (g : A → ℤ) (m : List A → Letters k A) (x : Words k A) :
    taylor (adjust g m) x = -taylor m (parity g x) := by
  have e : taylor (adjust g m) = -(taylor m).comp (parity g) := by
    apply ext_word
    intro w
    rw [LinearMap.neg_apply,LinearMap.comp_apply,parity_word,map_smul,← neg_smul,
      taylor_word,taylor_word,neg_sign,add_comm]
    cases w with
    | nil => exact (smul_zero _).symm
    | cons a l => rfl
  exact LinearMap.congr_fun e x

theorem right_project (g : A → ℤ) (m : List A → Letters k A) (x : Words k A) :
    corestrict (rightBar g m x) = taylor m x := by
  rw [← invol g m,right_adjust,map_neg,adjust_taylor]
  exact congrArg Neg.neg
    (LinearMap.congr_fun (HigherReconstruction.BarNormalizedDefect.corestrict_insertion
      g (adjust g m)) _)

theorem eq2_sum (g : A → ℤ) (m : List A → Letters k A) :
    Eq2 g m ↔ ∀ w, ((insertionSites w).map fun p => taylor m (suffixAt g m p)).sum = 0 := by
  simp only [Eq2,right_project,right_word,map_list_sum,List.map_map,Function.comp_def]

theorem eq4_sum (g : A → ℤ) (h : B → ℤ) (m : List A → Letters k A)
    (r : List B → Letters k B) (f : List A → Letters k B) :
    Eq4 g h m r f ↔ ∀ w, ((insertionSites w).map fun p => taylor f (suffixAt g m p)).sum =
      ((cuts w).map fun p => taylor r (p.map (letter ∘ f)).prod).sum := by
  have cp (x : Words k A) : corestrict (expand f x) = taylor f x :=
    LinearMap.congr_fun (corestrict_expand f) x
  simp only [Eq4,right_project,cp,right_word,expand_word,map_list_sum,List.map_map,Function.comp_def]

/-- Strictly odd inputs include arbitrary integer representatives of odd
parity, not just degree one generators. -/
theorem odd_inputs (g : A → ℤ) (m : List A → Letters k A) (w : List A)
    (hw : ∀ a ∈ w, g a ≡ 0 [ZMOD 2]) : adjust g m w = -m w := by
  have e : degree g w ≡ 0 [ZMOD 2] := by
    induction w with
    | nil => exact Int.ModEq.refl 0
    | cons a w ih =>
      have r := (hw a List.mem_cons_self).add (ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)))
      rwa [add_zero (0:ℤ)] at r
  rw [adjust,koszulSign_add,sign_congr e,sign_zero,mul_one,sign_one,neg_one_smul]

theorem degree_one (g : A → ℤ) (m : List A → Letters k A) {x : Words k A}
    (hx : x ∈ Homogeneous k g 0) : taylor (adjust g m) x = -taylor m x := by
  rw [adjust_taylor,parity_grade hx,sign_zero,one_smul]

end Smith

#print axioms Smith.eq2_sum
#print axioms Smith.eq4_sum
#print axioms Smith.odd_inputs
#print axioms Smith.degree_one
end HigherReconstruction.Characteristic.Unfold
