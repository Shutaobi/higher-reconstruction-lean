import HigherReconstruction.PeifferBarInsertion

/-! # Finite operations to full bar identities without assuming the latter -/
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

structure Squares (N : Coeff k (A × M) (A × M)) : Prop where
  one : ∀ x, N.a (N.a x) = 0
  two : ∀ x y, N.b (N.a x) y +
    N.a (N.b x y) +
    N.b (twist (k:=k) x) (N.a y) = 0
  three : ∀ x y z, N.c (N.a x) y z +
    N.b (N.b x y) z +
    N.a (N.c x y z) +
    N.c (twist (k:=k) x) (N.a y) z +
    N.b (twist (k:=k) x) (N.b y z) +
    N.c (twist (k:=k) x) (twist (k:=k) y) (N.a z) = 0
  four : ∀ x y z w, N.c (N.b x y) z w +
    N.b (N.c x y z) w +
    N.c (twist (k:=k) x) (N.b y z) w +
    N.b (twist (k:=k) x) (N.c y z w) +
    N.c (twist (k:=k) x) (twist (k:=k) y) (N.b z w) = 0

structure Commutes (O : Coeff k (A × M) (Λ × D)) (N : Coeff k (A × M) (A × M))
    (T : Coeff k (Λ × D) (Λ × D)) : Prop where
  one : ∀ x, T.a (O.a x) =
    O.a (N.a x)
  two : ∀ x y, T.b (O.a x) (O.a y) + T.a (O.b x y) =
    O.b (N.a x) y +
    O.a (N.b x y) +
    O.b (twist (k:=k) x) (N.a y)
  three : ∀ x y z, T.c (O.a x) (O.a y) (O.a z) + T.b (O.b x y) (O.a z) +
      T.b (O.a x) (O.b y z) + T.a (O.c x y z) =
    O.c (N.a x) y z +
    O.b (N.b x y) z +
    O.a (N.c x y z) +
    O.c (twist (k:=k) x) (N.a y) z +
    O.b (twist (k:=k) x) (N.b y z) +
    O.c (twist (k:=k) x) (twist (k:=k) y) (N.a z)

theorem expand₁ (i : P.Idx) : read Q Q T (expand (raw P Q O) (word [i])) =
    T.a (O.a (P.elt i)) := by
  rw [expand_singleton,read₁,raw,LinearEquiv.apply_symm_apply]

theorem expand₂ (i j : P.Idx) : read Q Q T (expand (raw P Q O) (word [i,j])) =
    T.b (O.a (P.elt i)) (O.a (P.elt j)) + T.a (O.b (P.elt i) (P.elt j)) := by
  have c : cuts [i,j] = [[[i],[j]],[[i,j]]] := rfl
  rw [expand_word,c]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,List.sum_cons,List.sum_nil,
    mul_one,add_zero,Function.comp_apply,map_add,read₂,read₁,raw,LinearEquiv.apply_symm_apply]

theorem expand₃ (i j l : P.Idx) : read Q Q T (expand (raw P Q O) (word [i,j,l])) =
    T.c (O.a (P.elt i)) (O.a (P.elt j)) (O.a (P.elt l)) +
      T.b (O.b (P.elt i) (P.elt j)) (O.a (P.elt l)) +
      T.b (O.a (P.elt i)) (O.b (P.elt j) (P.elt l)) +
      T.a (O.c (P.elt i) (P.elt j) (P.elt l)) := by
  have c : cuts [i,j,l] = [[[i],[j],[l]],[[i,j],[l]],[[i],[j,l]],[[i,j,l]]] := rfl
  rw [expand_word,c]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,List.sum_cons,List.sum_nil,
    mul_one,add_zero,Function.comp_apply,map_add,← mul_assoc,read₃,read₂,read₁,raw,
    LinearEquiv.apply_symm_apply,add_assoc]

theorem square (h : Squares N) (degree : Weight P.g (raw P P N)) :
    (insertionBar P.g (raw P P N)).comp (insertionBar P.g (raw P P N)) = 0 := by
  apply square_of P.two degree
  intro w short
  apply P.ev.injective
  rw [map_zero]
  change read P P N _ = 0
  match w with
  | [] => rw [insertionBar_word]; exact map_zero _
  | [i] => rw [insert₁,h.one]
  | [i,j] => rw [insert₂,h.two]
  | [i,j,l] => rw [insert₃,h.three]
  | [i,j,l,r] => rw [insert₄,h.four]
  | _::_::_::_::_::_ => simp at short

theorem intertwine (h : Commutes O N T) (degree : Weight P.g (raw P P N))
    (degree' : Weight Q.g (raw Q Q T)) (gr : Graded P.g Q.g (raw P Q O)) :
    (insertionBar Q.g (raw Q Q T)).comp (expand (raw P Q O)) =
      (expand (raw P Q O)).comp (insertionBar P.g (raw P P N)) := by
  apply map_of P.two Q.two degree degree' gr
  intro w short
  apply Q.ev.injective
  change read Q Q T _ = read P Q O _
  match w with
  | [] =>
    rw [expand_empty, insertionBar_word]
    have h₀ : read Q Q T (word []) = 0 := by simp [read,taylor_word]
    exact h₀.trans (map_zero _).symm
  | [i] => rw [expand₁,insert₁,h.one]
  | [i,j] => rw [expand₂,insert₂,h.two]
  | [i,j,l] => rw [expand₃,insert₃,h.three]
  | _::_::_::_::_ => simp at short

end Coeff
#print axioms Coeff.square
#print axioms Coeff.intertwine
end HigherReconstruction.PeifferBar

