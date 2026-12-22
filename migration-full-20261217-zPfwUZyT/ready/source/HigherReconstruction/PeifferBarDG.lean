import HigherReconstruction.PeifferBarCriterion

/-!
# The strict bar dg side of the two-term Peiffer extension

Signs are b₁ = −d and b₂(x,y) = (−1)^|sx| μ(x,y). In particular the
Koszul sign is the suspended one. The two-odd product is zero, and its
Leibniz compatibility is precisely Peiffer, via TwoTerm.leibniz.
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
variable (X : Extension k A Λ D) (P : Chart k A M) (Q : Chart k Λ D)
  (a : FixedPhi.Actions k C A M) (m : a.cycles)


theorem twist_twist (x : A × M) : twist (k:=k) (twist (k:=k) x) = x := by
  simp [twist_apply]

def dg : Coeff k (Λ × D) (Λ × D) where
  a := -d X
  b := (μ X).comp twist
  c := 0

theorem dg_sign (x y : Λ × D) :
    twist (k:=k) (μ X (twist (k:=k) x) y) = -μ X x (twist (k:=k) y) := by
  simp [twist_apply,μ_apply,add_comm]

theorem dg_squares : Coeff.Squares (dg X) where
  one x := by simp [dg,d_squared]
  two x y := by
    have e₁ : twist (k:=k) (d X x) = -d X x := by simp [twist_apply,TwoTerm.d_apply]
    have e₂ : d X (twist (k:=k) x) = d X x := rfl
    have e₃ : TwoTerm.parity (twist (k:=k) x) = -x := by
      rfl
    simp only [dg,LinearMap.neg_apply,LinearMap.comp_apply,map_neg,twist_twist,e₁,
      leibniz,e₂,e₃,neg_neg]
    abel
  three x y z := by
    simp [dg,dg_sign,twist_twist,target_assoc]
  four x y z w := by simp [dg]

theorem dg_weight : Weight Q.g (Coeff.raw Q Q (dg X)) := by
  intro w ne
  match w with
  | [i] =>
    rw [Coeff.raw]
    apply Q.weight
    cases i <;> simp [Chart.g,Chart.elt_left,Chart.elt_right,InDegree,dg,TwoTerm.d_apply,degree]
  | [i,j] =>
    rw [Coeff.raw]
    apply Q.weight
    cases i <;> cases j <;>
      simp [Chart.g,Chart.elt_left,Chart.elt_right,InDegree,dg,μ_apply,degree,twist_apply]
  | [_,_,_] => simp [Coeff.raw,dg]
  | _::_::_::_::_ => simp [Coeff.raw]

def target : Model k Q.Idx A where
  g := Q.g
  u := Q.u
  m := Coeff.raw Q Q (dg X)
  proj := X.q.toLinearMap.comp ((LinearMap.fst k Λ D).comp Q.ev.toLinearMap)
  nonpos i := (Q.two i).2
  grade := dg_weight X Q
  unitGrade := Q.gu
  unitUnary := by simp [Coeff.raw,dg,Chart.elt_unit,unit,TwoTerm.d_apply]
  unitLeft i := by
    apply Q.ev.injective
    have eq : twist (k:=k) (unit : Λ × D) = -unit := by simp [twist_apply,unit]
    rw [Coeff.raw,LinearEquiv.apply_symm_apply,map_neg,Q.elt_unit]
    change μ X (twist (k:=k) unit) (Q.elt i) = -Q.elt i
    rw [eq,map_neg,LinearMap.neg_apply,(target_unit X _).1]
  unitRight i := by
    apply Q.ev.injective
    rw [Coeff.raw,LinearEquiv.apply_symm_apply,map_smul,Q.elt_unit]
    change μ X (twist (k:=k) (Q.elt i)) unit = koszulSign k (Q.g i) • Q.elt i
    rw [(target_unit X _).2,Q.sign]
  unitHigher w _ len := by
    match w with
    | [] | [_] | [_,_] => simp at len
    | [_,_,_] => simp [Coeff.raw,dg]
    | _::_::_::_::_ => rfl
  projUnit := by
    change X.q (Q.elt Q.u).1 = 1
    rw [Q.elt_unit];exact map_one _
  projGrade i ne := by
    change X.q (Q.elt i).1 = 0
    rw [show (Q.elt i).1 = 0 by by_contra hn;exact ne ((Q.elt_deg i).1 hn),map_zero]
  projUnary i := by
    change X.q (Q.ev (Coeff.raw Q Q (dg X) [i])).1 = 0
    rw [Coeff.raw,LinearEquiv.apply_symm_apply]
    exact (X.exactAt _).mpr ⟨-(Q.elt i).2,map_neg _ _⟩
  projPair i j _ _ := by
    change X.q (Q.ev (Coeff.raw Q Q (dg X) [i,j])).1 = -(X.q (Q.elt i).1 * X.q (Q.elt j).1)
    simp [Coeff.raw,dg,μ_apply,twist_apply]
  square := Coeff.square Q (dg X) (dg_squares X) (dg_weight X Q)

#print axioms dg_squares
#print axioms target
end HigherReconstruction.PeifferBar

