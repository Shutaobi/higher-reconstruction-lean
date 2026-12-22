import HigherReconstruction.HHBarUnfoldBase
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! A signed collapse is *not* injective on words. It becomes injective after
corestriction in a fixed degree. On products it is twisted by a bicharacter. -/

abbrev Bi (k : Type*) [Field k] (d : Bool) (g : A → ℤ) (i p : ℤ) :=
  Supported k fun w => origin g w ≡ i [ZMOD 2] ∧ charge d w ≡ p [ZMOD 2]

theorem bi_word (d : Bool) (g : A → ℤ) (w : List (A × ℤ)) :
    word (k:=k) w ∈ Bi k d g (origin g w) (charge d w) := supported_word ⟨rfl,rfl⟩

theorem bi_mul {j : ℤ} {x y : Words k (A × ℤ)}
    (hx : x ∈ Bi k d g i p) (hy : y ∈ Bi k d g j q) :
    x * y ∈ Bi k d g (i+j) (p+q) := by
  apply supported_mul hx hy
  intro l r hl hr
  rw [origin_append, charge_append]
  exact ⟨hl.1.add hr.1,hl.2.add hr.2⟩

theorem Parity.bi {δ : ℤ} {f : List A → Letters k B} (hf : Parity g h δ f)
    (d : Bool) (w : List (A × ℤ)) : letter (lift d g h δ f w) ∈
      Bi k d h (origin g w + δ) (charge d w) := by
  apply combination_mem
  intro b hb
  have e := (hf.support d w b hb).2
  apply supported_word
  simpa only [origin, charge, degree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero] using e

def collapse (d : Bool) (g : A → ℤ) : Words k (A × ℤ) →ₗ[k] Words k A :=
  Finsupp.linearCombination k fun i =>
    koszulSign k (cross d g (FreeMonoid.toList i)) • word ((FreeMonoid.toList i).map Prod.fst)

@[simp] theorem collapse_word (d : Bool) (g : A → ℤ) (w : List (A × ℤ)) :
    collapse d g (word (k:=k) w) = koszulSign k (cross d g w) • word (w.map Prod.fst) := by
  let v : FreeMonoid (A × ℤ) → Words k A := fun i =>
    koszulSign k (cross d g (FreeMonoid.toList i)) • word ((FreeMonoid.toList i).map Prod.fst)
  change Finsupp.linearCombination k v (Finsupp.single (FreeMonoid.ofList w) 1) =
    v (FreeMonoid.ofList w)
  rw [Finsupp.linearCombination_single, one_smul]

@[simp] theorem collapse_one (d : Bool) (g : A → ℤ) : collapse d g (1 : Words k (A × ℤ)) = 1 := by
  rw [← word_nil, collapse_word, cross, sign_zero, one_smul, List.map_nil, word_nil]

@[simp] theorem collapse_letter (d : Bool) (g : A → ℤ) (x : Letters k (A × ℤ)) :
    collapse d g (letter x) = letter (forget x) := by
  have eq : (collapse (k:=k) d g).comp letter = letter.comp forget := by
    apply Finsupp.lhom_ext
    intro a r
    rw [LinearMap.comp_apply, LinearMap.comp_apply, letter_single, map_smul, collapse_word,
      cross_one, sign_zero, one_smul, forget_single, letter_single]
    rfl
  exact LinearMap.congr_fun eq x

theorem collapse_corestrict (d : Bool) (g : A → ℤ) (x : Words k (A × ℤ)) :
    forget (corestrict x) = corestrict (collapse d g x) := by
  have eq : forget.comp corestrict = corestrict.comp (collapse (k:=k) d g) := by
    apply ext_word
    intro w
    cases w with
    | nil => simp [corestrict_word]
    | cons a w => cases w <;> simp [corestrict_word, cross_one, sign_zero]
  exact LinearMap.congr_fun eq x

theorem collapse_word_mul (d : Bool) (g : A → ℤ) (l r : List (A × ℤ))
    (hl : charge d l ≡ p [ZMOD 2]) (hr : origin g r ≡ q [ZMOD 2]) :
    collapse d g (word (k:=k) l * word r) =
    koszulSign k (p*q) • (collapse d g (word l) * collapse d g (word r)) := by
  rw [← word_append, collapse_word, List.map_append, word_append, cross_append, koszulSign_add,
    sign_congr (hl.mul hr), koszulSign_add, collapse_word, collapse_word, smul_mul_assoc,
    mul_smul_comm, smul_smul, smul_smul, mul_comm _ (koszulSign k (p*q)), mul_assoc]

theorem collapse_mul {j : ℤ} {x y : Words k (A × ℤ)}
    (hx : x ∈ Bi k d g i p) (hy : y ∈ Bi k d g j q) :
    collapse d g (x*y) = koszulSign k (p*j) • (collapse d g x * collapse d g y) := by
  let F := collapse (k:=k) d g
  let s := koszulSign k (p*j)
  refine sub_eq_zero.mp (linear_kill (F.comp (LinearMap.mulRight k y) -
    s • (LinearMap.mulRight k (F y)).comp F) ?_ hx)
  intro l hl
  refine linear_kill (F.comp (LinearMap.mulLeft k (word l)) -
    s • (LinearMap.mulLeft k (F (word l))).comp F) ?_ hy
  intro r hr
  exact sub_eq_zero.mpr (collapse_word_mul d g l r hl.2 hr.1)

#print axioms collapse_mul
#print axioms collapse_corestrict
end HigherReconstruction.Characteristic.Unfold
