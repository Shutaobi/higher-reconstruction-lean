import HigherReconstruction.DiagonalSelectedCOSGround
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap BarMarked
open scoped Classical
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 170000
variable {k A B : Type} [Field k]

/-- Koszul sign from the tensor of the degree +1 unsuspension maps
of COS, (1.1), in left-to-right word order. -/
def tensorExponent (g : A → ℤ) : List A → ℤ
  | [] => 0
  | x::xs => g x * xs.length + tensorExponent g xs

def desuspendRows (g : A → ℤ) (m : List A → Letters k B) : List A → Letters k B :=
  fun w => koszulSign k (tensorExponent g w) • m w

def cosSuspendRows (g : A → ℤ) (degreeOf : ℕ → ℤ)
    (m : List A → Letters k B) : List A → Letters k B :=
  fun w => koszulSign k (degreeOf w.length + w.length - 1 + tensorExponent g w) • m w

/-- Eq. (1.1)'s extra scalar is -1 on operations, since their ordinary
degree is 2-i; the arity-dependent tensor Koszul signs cancel. -/
theorem cos_ops (g : A → ℤ) (m : List A → Letters k B) :
    cosSuspendRows g (fun i => 2-(i:ℤ)) (desuspendRows g m) = fun w => -m w := by
  funext w
  unfold cosSuspendRows desuspendRows
  rw [show 2-(w.length:ℤ)+w.length-1 = 1 by omega,koszulSign_add,smul_smul,mul_assoc,
    Characteristic.sign_square,mul_one]
  simp [koszulSign]

/-- On ordinary-degree 1-i Taylor maps COS has no extra scalar.
In particular the first term and all strict unit rows are unchanged. -/
theorem cos_taylor (g : A → ℤ) (f : List A → Letters k B) :
    cosSuspendRows g (fun i => 1-(i:ℤ)) (desuspendRows g f) = f := by
  funext w
  unfold cosSuspendRows desuspendRows
  rw [show 1-(w.length:ℤ)+w.length-1 = 0 by omega,zero_add,smul_smul,Characteristic.sign_square,one_smul]

theorem insertion_neg (g : A → ℤ) (m : Ops k A) :
    insertionBar g (fun w => -m w) = -insertionBar g m := by
  apply ext_word
  intro w
  rw [LinearMap.neg_apply,insertionBar_word,insertionBar_word]
  have e (p : ThreePieces A) : insertAt g (fun q => -m q) p = -insertAt g m p := by
    simp only [insertAt,map_neg,mul_neg,neg_mul,smul_neg]
  have l (xs : List (ThreePieces A)) : (xs.map (insertAt g (fun q => -m q))).sum =
      -(xs.map (insertAt g m)).sum := by
    induction xs with
    | nil => simp
    | cons a l ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,e a,ih,neg_add]
  exact l _

/-- Passing to exactly the COS suspended signs changes both bar
differentials by a global minus, and the same all-word functor
still intertwines them. No degree-one or identity arrows are shifted. -/
theorem cos_chain (g : A → ℤ) (h : B → ℤ) (m : Ops k A) (n : Ops k B)
    (f : List A → Letters k B) (c : CoalChain g h m n f) :
    CoalChain g h (cosSuspendRows g (fun i => 2-(i:ℤ)) (desuspendRows g m))
      (cosSuspendRows h (fun i => 2-(i:ℤ)) (desuspendRows h n))
      (cosSuspendRows g (fun i => 1-(i:ℤ)) (desuspendRows g f)) := by
  rw [cos_ops,cos_ops,cos_taylor]
  intro w
  rw [insertion_neg,insertion_neg,LinearMap.neg_apply,LinearMap.neg_apply,map_neg]
  exact congrArg Neg.neg (c w)

/-- The unsuspended COS table has positive identity multiplication on
both sides, at the original label. Thus the unital quotient in
COS Lemma 3.9 uses precisely these singleton unit rows. -/
theorem cos_desuspended_units {O : Type} (H : Incidence A O) (g : A → ℤ)
    (u : O → A) (m : Ops k A) (q : Objectwise H g u m) :
    (∀ a, desuspendRows g m [u (H.source a),a] = Finsupp.single a 1) ∧
    (∀ a, desuspendRows g m [a,u (H.target a)] = Finsupp.single a 1) ∧
    (∀ w, (∃ x, u x ∈ w) → w.length ≠ 2 → desuspendRows g m w = 0) := by
  refine ⟨?_,?_,fun w hu hw => by rw [desuspendRows,q.vanish w hu hw,smul_zero]⟩
  · intro a
    have d : tensorExponent g [u (H.source a),a] = -1 := by
      simp [tensorExponent,q.unit_degree]
    rw [desuspendRows,d,q.lunit]
    simp [koszulSign]
  · intro a
    have d : tensorExponent g [a,u (H.target a)] = g a := by simp [tensorExponent]
    rw [desuspendRows,d,q.runit,Finsupp.smul_single,smul_eq_mul,Characteristic.sign_square]

#print axioms cos_desuspended_units
#print axioms cos_ops
#print axioms cos_taylor
#print axioms insertion_neg
#print axioms cos_chain
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
