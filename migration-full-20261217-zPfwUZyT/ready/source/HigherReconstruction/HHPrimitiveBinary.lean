import HigherReconstruction.HHPrimitiveCentral

/-!
# §4: arity two forces multiplicativity of the actual unary map

Compare each side of the bar equation on a two-letter word and
unsuspend both binary operations with the same sign. No multiplicative
property of a lift is supplied as an input.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap

universe u
variable {k A B : Type u} [Field k] {g : A → ℤ} {h : B → ℤ}
  {m : Arrays k A A} {n : Arrays k B B} {c : Arrays k A B}

private theorem read_letter (x : Letters k A) : corestrict (letter x) = x := by
  have eq : (corestrict (k:=k) (A:=A)).comp letter = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro a r
    simp only [LinearMap.comp_apply,letter_single,map_smul,corestrict_word,
      Finsupp.smul_single',mul_one,LinearMap.id_apply]
  exact LinearMap.congr_fun eq x

theorem insertion_pair (g : A → ℤ) (minimal : ∀ a, m [a] = 0) (a b : A) :
    insertionBar g m (word [a,b]) = letter (m [a,b]) := by
  have sites : insertionSites [a,b] = [([], [a], [b]), ([],[a,b],[]), ([a],[b],[])] := rfl
  rw [insertionBar_word,sites]
  simp [insertAt, minimal, degree, sign_zero, word_nil]

theorem insertion_letter (g : A → ℤ) (minimal : ∀ a, m [a] = 0) (x : Letters k A) :
    insertionBar g m (letter x) = 0 := by
  have eq : (insertionBar g m).comp letter = 0 := by
    apply Finsupp.lhom_ext
    intro a r
    have sites : insertionSites [a] = [([],[a],[])] := rfl
    simp [letter_single,insertionBar_word,sites,insertAt,minimal]
  exact LinearMap.congr_fun eq x

theorem expand_letter (c : Arrays k A B) (x : Letters k A) :
    expand c (letter x) = letter (unary c x) := by
  have eq : (expand c).comp letter = letter.comp (unary c) := by
    apply Finsupp.lhom_ext
    intro a r
    simp [letter_single,unary]
  exact LinearMap.congr_fun eq x

theorem expand_pair (c : Arrays k A B) (a b : A) :
    expand c (word [a,b]) = letter (c [a]) * letter (c [b]) + letter (c [a,b]) := by
  have two : cuts [a,b] = [[[a],[b]], [[a,b]]] := rfl
  rw [expand_word,two]
  simp

theorem pair_chain (minimal : ∀ a, m [a] = 0) (minimal' : ∀ b, n [b] = 0)
    (chain : (insertionBar h n).comp (expand c) = (expand c).comp (insertionBar g m))
    (a b : A) :
    unary c (m [a,b]) =
      (corestrict.comp (insertionBar h n)) (letter (c [a]) * letter (c [b])) := by
  have eq := LinearMap.congr_fun chain (word [a,b])
  rw [LinearMap.comp_apply,LinearMap.comp_apply,expand_pair,map_add,
    insertion_letter _ minimal',add_zero,insertion_pair _ minimal,expand_letter] at eq
  rw [LinearMap.comp_apply,eq,read_letter]

theorem pair_unsuspended (minimal : ∀ a, m [a] = 0) (minimal' : ∀ b, n [b] = 0)
    (gc : Graded g h c)
    (chain : (insertionBar h n).comp (expand c) = (expand c).comp (insertionBar g m))
    (a b : A) :
    unary c (targetPair g m (Finsupp.single a 1) (Finsupp.single b 1)) =
      targetPair h n (c [a]) (c [b]) := by
  have hs : m [a,b] = koszulSign k (g a) •
      targetPair g m (Finsupp.single a 1) (Finsupp.single b 1) := by
    have hh := pair_sign (h := g) (corestrict.comp (insertionBar g m)) a b
    rwa [LinearMap.comp_apply,insertion_pair g minimal,read_letter] at hh
  have eq := pair_chain minimal minimal' chain a b
  have wt : ∀ y ∈ (c [a]).support, h y = g a := by
    intro y hy
    simpa only [degree,List.map_singleton,List.sum_singleton] using gc [a] (by simp) y hy
  rw [hs,map_smul,signed_binary _ h (targetPair h n) (pair_sign _),
      parityLetter_grade h (g a) _ wt,map_smul,LinearMap.smul_apply] at eq
  have eq' := congrArg (fun t : Letters k B => koszulSign k (g a) • t) eq
  simpa only [sign_smul_involutive] using eq'

theorem unary_product (minimal : ∀ a, m [a] = 0) (minimal' : ∀ b, n [b] = 0)
    (gc : Graded g h c)
    (chain : (insertionBar h n).comp (expand c) = (expand c).comp (insertionBar g m))
    (x y : Letters k A) :
    unary c (targetPair g m x y) = targetPair h n (unary c x) (unary c y) := by
  let L := (targetPair g m).compr₂ (unary c)
  let R := (targetPair h n).compl₁₂ (unary c) (unary c)
  change L x y = R x y
  have eq : L = R := by
    apply Finsupp.lhom_ext
    intro a r
    apply Finsupp.lhom_ext
    intro b s
    have ha : r • (Finsupp.single a (1:k)) = Finsupp.single a r := by
      rw [Finsupp.smul_single',mul_one]
    have hb : s • (Finsupp.single b (1:k)) = Finsupp.single b s := by
      rw [Finsupp.smul_single',mul_one]
    have e : L (Finsupp.single a 1) (Finsupp.single b 1) =
        R (Finsupp.single a 1) (Finsupp.single b 1) := by
      simp only [L,R,LinearMap.compr₂_apply,LinearMap.compl₁₂_apply,unary_single]
      exact pair_unsuspended minimal minimal' gc chain a b
    rw [← ha,← hb]
    simp only [map_smul,LinearMap.smul_apply,e]
  rw [eq]

#print axioms insertion_pair
#print axioms pair_chain
#print axioms pair_unsuspended
#print axioms unary_product
end HigherReconstruction.HHPrimitive

