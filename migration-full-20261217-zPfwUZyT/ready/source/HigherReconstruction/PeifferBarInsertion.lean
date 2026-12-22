import HigherReconstruction.PeifferBarTaylor

/-! # Projected signed insertion formulas through arity four -/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]

variable {A M Λ D C : Type u}
  [Ring A] [Ring Λ] [Algebra k A] [Algebra k Λ]
  [AddCommGroup M] [Module k M] [AddCommGroup D] [Module k D]
  [CommRing C] [Module C M] [SMulCommClass C k M]

open PeifferLinear PeifferBridge

namespace Coeff
variable (P : Chart k A M) (Q : Chart k Λ D)
  (O : Coeff k (A × M) (Λ × D)) (N : Coeff k (A × M) (A × M))
  (T : Coeff k (Λ × D) (Λ × D))

private theorem word₁ (i : I) :
    word (k:=k) [i] = letter (Finsupp.single i 1) := by rw [letter_single,one_smul]

private theorem word₂ (i j : I) :
    word (k:=k) [i,j] = word [i] * word [j] := word_append [i] [j]

theorem evElt (i : P.Idx) : P.ev (Finsupp.single i 1) = P.elt i := rfl

private theorem sign₀ : koszulSign k (degree P.g []) = 1 := by simp [degree,koszulSign]
private theorem sign₁ (i : P.Idx) :
    koszulSign k (degree P.g [i]) = koszulSign k (P.g i) := by simp [degree]

private theorem signB (i : P.Idx) (x : A × M) :
    koszulSign k (P.g i) • O.b (P.elt i) x = O.b (twist (k:=k) (P.elt i)) x := by
  rw [← P.sign,map_smul,LinearMap.smul_apply]

private theorem signC (i : P.Idx) (x y : A × M) :
    koszulSign k (P.g i) • O.c (P.elt i) x y = O.c (twist (k:=k) (P.elt i)) x y := by
  rw [← P.sign,map_smul,LinearMap.smul_apply,LinearMap.smul_apply]

private theorem signCC (i j : P.Idx) (x : A × M) :
    koszulSign k (degree P.g [i,j]) • O.c (P.elt i) (P.elt j) x =
      O.c (twist (k:=k) (P.elt i)) (twist (k:=k) (P.elt j)) x := by
  rw [P.sign₂,← P.sign,← P.sign,map_smul,LinearMap.smul_apply,map_smul,
    LinearMap.smul_apply,LinearMap.smul_apply,mul_smul,smul_comm (koszulSign k (P.g i)) (koszulSign k (P.g j))]

theorem insert₁ (i : P.Idx) :
    read P Q O (insertionBar P.g (raw P P N) (word [i])) =
      O.a (N.a (P.elt i)) := by
  have sites : insertionSites [i] =
      [([],[i],[])] := rfl

  rw [insertionBar_word,sites]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, insertAt,
    map_smul]
  simp only [word_nil, one_mul, mul_one, raw, read₁, LinearEquiv.apply_symm_apply, sign₀, one_smul]

theorem insert₂ (i j : P.Idx) :
    read P Q O (insertionBar P.g (raw P P N) (word [i,j])) =
      O.b (N.a (P.elt i)) (P.elt j) +
      O.a (N.b (P.elt i) (P.elt j)) +
      O.b (twist (k:=k) (P.elt i)) (N.a (P.elt j)) := by
  have sites : insertionSites [i,j] =
      [([],[i],[j]),([],[i,j],[]),([i],[j],[])] := rfl

  rw [insertionBar_word,sites]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, insertAt,
    map_add, map_smul]
  simp only [word_nil, one_mul, mul_one, raw, word₁, read₁, read₂, LinearEquiv.apply_symm_apply, evElt,
    sign₀, one_smul, sign₁, signB, add_assoc]

theorem insert₃ (i j l : P.Idx) :
    read P Q O (insertionBar P.g (raw P P N) (word [i,j,l])) =
      O.c (N.a (P.elt i)) (P.elt j) (P.elt l) +
      O.b (N.b (P.elt i) (P.elt j)) (P.elt l) +
      O.a (N.c (P.elt i) (P.elt j) (P.elt l)) +
      O.c (twist (k:=k) (P.elt i)) (N.a (P.elt j)) (P.elt l) +
      O.b (twist (k:=k) (P.elt i)) (N.b (P.elt j) (P.elt l)) +
      O.c (twist (k:=k) (P.elt i)) (twist (k:=k) (P.elt j)) (N.a (P.elt l)) := by
  have sites : insertionSites [i,j,l] =
      [([],[i],[j,l]),([],[i,j],[l]),([],[i,j,l],[]),([i],[j],[l]),([i],[j,l],[]),([i,j],[l],[])] := rfl

  rw [insertionBar_word,sites]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, insertAt,
    map_add, map_smul]
  simp only [word_nil, one_mul, mul_one, raw, word₂, word₁, ← mul_assoc, read₁, read₂, read₃,
    LinearEquiv.apply_symm_apply, evElt, sign₀, one_smul, sign₁, signB, signC, signCC,
    add_assoc]

theorem insert₄ (i j l r : P.Idx) :
    read P Q O (insertionBar P.g (raw P P N) (word [i,j,l,r])) =
      O.c (N.b (P.elt i) (P.elt j)) (P.elt l) (P.elt r) +
      O.b (N.c (P.elt i) (P.elt j) (P.elt l)) (P.elt r) +
      O.c (twist (k:=k) (P.elt i)) (N.b (P.elt j) (P.elt l)) (P.elt r) +
      O.b (twist (k:=k) (P.elt i)) (N.c (P.elt j) (P.elt l) (P.elt r)) +
      O.c (twist (k:=k) (P.elt i)) (twist (k:=k) (P.elt j)) (N.b (P.elt l) (P.elt r)) := by
  have sites : insertionSites [i,j,l,r] =
      [([],[i],[j,l,r]),([],[i,j],[l,r]),([],[i,j,l],[r]),([],[i,j,l,r],[]),([i],[j],[l,r]),([i],[j,l],[r]),([i],[j,l,r],[]),([i,j],[l],[r]),([i,j],[l,r],[]),([i,j,l],[r],[])] := rfl
  have z0 (x : Letters k P.Idx) : read P Q O (word [] * letter x * word [j,l,r]) = 0 :=
    read₄ P Q O _ _ _ rfl
  have z1 (x : Letters k P.Idx) : read P Q O (word [i] * letter x * word [l,r]) = 0 :=
    read₄ P Q O _ _ _ rfl
  have z2 (x : Letters k P.Idx) : read P Q O (word [i,j] * letter x * word [r]) = 0 :=
    read₄ P Q O _ _ _ rfl
  have z3 (x : Letters k P.Idx) : read P Q O (word [i,j,l] * letter x * word []) = 0 :=
    read₄ P Q O _ _ _ rfl
  rw [insertionBar_word,sites]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, insertAt,
    map_add, map_smul, z0, z1, z2, z3]
  simp only [word_nil, one_mul, mul_one, raw, map_zero, mul_zero, smul_zero, word₂, word₁, ← mul_assoc,
    read₂, read₃, LinearEquiv.apply_symm_apply, evElt, sign₀, one_smul, sign₁, signB,
    signC, signCC, add_zero, zero_add, add_assoc]


end Coeff

#print axioms Coeff.insert₄
end HigherReconstruction.PeifferBar

