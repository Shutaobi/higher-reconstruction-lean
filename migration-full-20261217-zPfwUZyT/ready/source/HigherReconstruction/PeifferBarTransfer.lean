import HigherReconstruction.PeifferBarMinimal

/-!
# Γ = −m₃ via an explicit strictly unital bar comparison

No transfer or comparison identity is an input. Build the linear term
from a section and the kernel inclusion, and the binary term from −v.
-/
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

open TwoTerm
variable (P : Chart k A M) (Q : Chart k Λ D)
  {X : Extension k A Λ D} {s : X.Choice} {a : FixedPhi.Actions k C A M}
  (p : Coefficients X s a) (t : X.Choice)

def morph : Coeff k (A × M) (Λ × D) where
  a := F₁ p t
  b := F₂ t M
  c := 0

omit [SMulCommClass C k M] in
theorem one_twist (x : A × M) :
    twist (k:=k) (F₁ p t x) = F₁ p t (twist (k:=k) x) := by
  simp [F₁_apply,twist_apply]

omit [SMulCommClass C k M] in
theorem two_twist (x y : A × M) :
    twist (k:=k) (F₂ t M x y) = F₂ t M x y := by
  simp [twist_apply,F₂_apply,homotopy_apply]

omit [SMulCommClass C k M] in
theorem two_left (x y : A × M) : F₂ t M (twist (k:=k) x) y = -F₂ t M x y := by
  simp [twist_apply,F₂_apply,homotopy_apply]

theorem morph_commutes : Coeff.Commutes (morph p t) (low a (minimal p t)) (dg X) where
  one x := by simp [dg,morph,low,F₁_cycle]
  two x y := by
    simp only [dg,morph,low,LinearMap.zero_apply,LinearMap.comp_apply,LinearMap.neg_apply,
      map_zero,zero_add,add_zero,one_twist]
    rw [keller_two,two_left,map_neg]
  three x y z := by
    have h₁ : F₂ t M (product a (TwoTerm.parity x) y) z =
        F₂ t M (product a x y) z := rfl
    have h₂ : F₂ t M (TwoTerm.parity x) (product a (TwoTerm.parity y) z) =
        F₂ t M x (product a y z) := rfl
    simp only [low_b,low_c,morph,dg,LinearMap.comp_apply,
      LinearMap.zero_apply,zero_add,add_zero,map_zero,two_twist,one_twist]
    simp only [twist_parity,map_neg,LinearMap.neg_apply,neg_neg,h₁,h₂,tri_apply]
    have e := keller_three p t x y z
    have eq (r s : Λ × D) : r + -s = -(s-r) := by abel
    rw [eq,← e]
    abel

omit [SMulCommClass C k M] in
theorem morph_degree : Graded P.g Q.g (Coeff.raw P Q (morph p t)) := by
  intro w ne
  match w with
  | [i] =>
    rw [Coeff.raw]
    apply Q.weight
    cases i <;> simp [Chart.g,Chart.elt_left,Chart.elt_right,InDegree,morph,F₁_apply,degree]
  | [i,j] =>
    rw [Coeff.raw]
    apply Q.weight
    cases i <;> cases j <;> simp [Chart.g,Chart.elt_left,Chart.elt_right,InDegree,morph,
      F₂_apply,homotopy_apply,degree]
  | [_,_,_] => simp [Coeff.raw,morph]
  | _::_::_::_::_ => simp [Coeff.raw]

omit [SMulCommClass C k M] in
theorem morph_strict : Strict P.u Q.u (Coeff.raw P Q (morph p t)) where
  unit := by
    apply Q.ev.injective
    rw [Coeff.raw,LinearEquiv.apply_symm_apply,P.elt_unit,Coeff.evElt,Q.elt_unit]
    exact F₁_unit p t
  higher w mem len := by
    match w with
    | [] | [_] => simp at len
    | [i,j] =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with e|e <;> subst_vars <;> simp [Coeff.raw,morph,Chart.elt_unit,
        (F₂_normal (M:=M) t _).1,(F₂_normal (M:=M) t _).2]
    | [_,_,_] => simp [Coeff.raw,morph]
    | _::_::_::_::_ => rfl

def comparison : Transition (source P a (minimal p t)) (target X Q) where
  f := Coeff.raw P Q (morph p t)
  grade := morph_degree P Q p t
  strict := morph_strict P Q p t
  id0 i _ := by
    change X.q (Q.ev (Coeff.raw P Q (morph p t) [i])).1 = (P.elt i).1
    rw [Coeff.raw,LinearEquiv.apply_symm_apply]
    exact t.lift _
  amap := Coeff.intertwine P Q _ _ _ (morph_commutes p t)
    (low_weight _ _ _) (dg_weight _ _) (morph_degree _ _ _ _)

#print axioms morph_commutes
#print axioms comparison
end HigherReconstruction.PeifferBar

