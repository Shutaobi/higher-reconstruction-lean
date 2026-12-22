import HigherReconstruction.HHBarUnfoldIso
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! Parity identities before adjoining the period.  These follow from the
graded identities on the ordinary Laurent lift and the actual collapse. -/

namespace Smith

variable {f : List A → Letters k B} {m : List A → Letters k A}

theorem fold_sign (g : A → ℤ) (x : Words k (A × ℤ)) :
    parity g (collapse false g x) = collapse false g (parity (wt false g) x) := by
  have e : (parity g).comp (collapse (k:=k) false g) =
      (collapse false g).comp (parity (wt false g)) := by
    apply ext_word
    intro w
    simp only [LinearMap.comp_apply, collapse_word, even_sign, one_smul, parity_word,
      map_smul, degree_wt, charge, step, sign_even, origin]
  exact LinearMap.congr_fun e x

theorem fold_plain (g : A → ℤ) (w : List A) :
    collapse (k:=k) false g (word (plain w)) = word w := by
  rw [collapse_word,even_sign,one_smul,plain_fst]

theorem expand_sign (hf : Parity g h 0 f) (x : Words k A) :
    parity h (expand f x) = expand f (parity g x) := by
  have e : (parity h).comp (expand f) = (expand f).comp (parity g) := by
    apply ext_word
    intro w
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← fold_plain g w,
      ← hf.collapse_expand,fold_sign,fold_sign,← hf.collapse_expand]
    exact congrArg (collapse false h)
      (LinearMap.congr_fun (parity_expand (hf.grade false)) (word (plain w)))
  exact LinearMap.congr_fun e x

theorem insert_sign (hm : Parity g g 1 m) (x : Words k A) :
    parity g (insertionBar g m x) = -insertionBar g m (parity g x) := by
  have e : (parity g).comp (insertionBar g m) = -(insertionBar g m).comp (parity g) := by
    apply ext_word
    intro w
    rw [LinearMap.comp_apply,LinearMap.neg_apply,LinearMap.comp_apply,← fold_plain g w,
      ← hm.collapse_insert,fold_sign,fold_sign,← hm.collapse_insert,
      parity_grade ((hm.form false).1 (plain w)),parity_word,map_smul,map_smul,map_smul,
      ← neg_sign,neg_smul]
  exact LinearMap.congr_fun e x

theorem twice (g : A → ℤ) (x : Words k A) : parity g (parity g x) = x := by
  have e : (parity g).comp (parity (k:=k) g) = LinearMap.id := by
    apply ext_word
    intro w
    rw [LinearMap.comp_apply,LinearMap.id_apply,parity_word,map_smul,parity_word,
      sign_smul_involutive]
  exact LinearMap.congr_fun e x

end Smith

#print axioms Smith.expand_sign
#print axioms Smith.insert_sign
end HigherReconstruction.Characteristic.Unfold
