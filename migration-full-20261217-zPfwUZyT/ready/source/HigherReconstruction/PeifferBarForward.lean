import HigherReconstruction.PeifferBarRecover
import HigherReconstruction.HHRebaseArrow

/-! # A fixed H⁰ first-section isomorphism produces actual bar maps -/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]

open TwoTerm
open HigherReconstruction.HHPrimitive.Rebase
namespace Fixed
variable {A B M N C D : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  [CommRing C] [CommRing D] [Module C M] [Module D N]
  [SMulCommClass C k M] [SMulCommClass D k N]
  {a : FixedPhi.Actions k C A M} {b : FixedPhi.Actions k D B N}
  {x : a.cycles} {y : b.cycles}
  (P : Chart k A M) (Q : Chart k B N) (f : FixedPhi.FirstIso x y)


def odd : M ≃ₗ[k] N :=
  { f.unary.e with map_smul' := f.kcomm }

def one : (A × M) ≃ₗ[k] B × N := f.h0.toLinearEquiv.prodCongr (odd f)

def cochain : B →ₗ[k] B →ₗ[k] N :=
  LinearMap.mk₂ k f.binary f.normal.add1 f.normal.smul1 f.normal.add2 f.normal.smul2

def two : (A × M) →ₗ[k] (A × M) →ₗ[k] B × N :=
  let L := f.h0.toLinearMap.comp (LinearMap.fst k A M)
  ((cochain f).compl₁₂ L L).compr₂ (LinearMap.inr k B N)

def coeff : Coeff k (A × M) (B × N) := ⟨(one f).toLinearMap,two f,0⟩

theorem one_apply (z : A × M) : one f z = (f.h0 z.1, f.unary.e z.2) := rfl

theorem two_apply (u v : A × M) :
    two f u v = (0,f.binary (f.h0 u.1) (f.h0 v.1)) := rfl

theorem two_even (u v : A × M) :
    two f u v = (0,cochain f (f.h0 u.1) (f.h0 v.1)) := rfl

theorem eq₂ (u v : A × M) :
    (low b y).b (one f u) (one f v) = one f ((low a x).b u v) := by
  have eL (i : A) (m : M) : f.unary.e (a.L i m) = b.L (f.h0 i) (f.unary.e m) := f.unary.left i m
  have eR (m : M) (i : A) : f.unary.e (a.R m i) = b.R (f.unary.e m) (f.h0 i) := f.unary.right m i
  simp [low_b,one_apply,product_apply,twist_apply,eL,eR]

theorem eq₃ (u v w : A × M) :
    (low b y).c (one f u) (one f v) (one f w) +
      (low b y).b (two f u v) (one f w) +
      (low b y).b (one f u) (two f v w) =
    two f ((low a x).b u v) w +
      one f ((low a x).c u v w) +
      two f (twist (k:=k) u) ((low a x).b v w) := by
  have e := congrFun (congrFun (congrFun f.arity3 (f.h0 u.1)) (f.h0 v.1)) (f.h0 w.1)
  simp only [FixedPhi.d2, FixedPhi.Actions.left, FixedPhi.Actions.right,
    Pi.sub_apply,FixedPhi.CoefficientEquiv.push3,AlgEquiv.symm_apply_apply] at e
  have ee : f.unary.e (x.val u.1 v.1 w.1) =
      b.L (f.h0 u.1) (f.binary (f.h0 v.1) (f.h0 w.1)) -
      f.binary (f.h0 u.1 * f.h0 v.1) (f.h0 w.1) +
      f.binary (f.h0 u.1) (f.h0 v.1 * f.h0 w.1) -
      b.R (f.binary (f.h0 u.1) (f.h0 v.1)) (f.h0 w.1) +
      y.val (f.h0 u.1) (f.h0 v.1) (f.h0 w.1) := by rw [e,sub_add_cancel]
  apply Prod.ext
  · simp [low_b,low_c,one_apply,two_even,tri_apply,ternary,product_apply,twist_apply]
  · have hn (r s : B) : f.binary r (-s) = -f.binary r s := map_neg (cochain f r) s
    simp [low_b,low_c,one_apply,two_even,tri_apply,ternary,product_apply,twist_apply,ee,hn,
      show ∀ r s, cochain f r s = f.binary r s from fun _ _ => rfl]
    abel

theorem commutes : Coeff.Commutes (coeff f) (low a x) (low b y) where
  one u := by simp [coeff,low]
  two u v := by
    have h₁ : (low a x).a = 0 := rfl
    have h₂ : (low b y).a = 0 := rfl
    simp only [coeff,h₁,h₂,LinearMap.zero_apply,LinearEquiv.coe_coe,map_zero,zero_add,add_zero,eq₂]
  three u v w := by
    simp only [coeff,LinearMap.zero_apply,LinearEquiv.coe_coe,map_zero,zero_add,add_zero]
    exact eq₃ f u v w

theorem weight : Graded P.g Q.g (Coeff.raw P Q (coeff f)) := by
  intro w ne
  match w with
  | [i] =>
    rw [Coeff.raw]
    apply Q.weight
    cases i <;> simp [Chart.g,Chart.elt_left,Chart.elt_right,InDegree,coeff,one_apply,degree]
  | [i,j] =>
    rw [Coeff.raw]
    apply Q.weight
    cases i <;> cases j <;>
      simp [Chart.g,Chart.elt_left,Chart.elt_right,InDegree,coeff,two_even,degree]
  | [_,_,_] => simp [Coeff.raw,coeff]
  | _::_::_::_::_ => simp [Coeff.raw]

theorem unital : Strict P.u Q.u (Coeff.raw P Q (coeff f)) where
  unit := by
    apply Q.ev.injective
    rw [Coeff.raw,LinearEquiv.apply_symm_apply,P.elt_unit,Coeff.evElt,Q.elt_unit]
    change one f TwoTerm.unit = TwoTerm.unit
    simp [one_apply,TwoTerm.unit]
  higher w mem len := by
    match w with
    | [] | [_] => simp at len
    | [i,j] =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with e|e <;> subst_vars <;> simp [Coeff.raw,coeff,two_apply,Chart.elt_unit,
        TwoTerm.unit,f.normal.one1,f.normal.one2]
    | [_,_,_] => simp [Coeff.raw,coeff]
    | _::_::_::_::_ => rfl

def arrow : Arrow (source P a x) (source Q b y) where
  f := Coeff.raw P Q (coeff f)
  grade := weight P Q f
  strict := unital P Q f
  commute := Coeff.intertwine P Q _ _ _ (commutes f) (low_weight _ _ _)
    (low_weight _ _ _) (weight _ _ _)

theorem real : Realizes f.h0 (source P a x) (source Q b y) (arrow P Q f).f := by
  intro i _
  change (Q.ev (Coeff.raw P Q (coeff f) [i])).1 = f.h0 (P.elt i).1
  rw [Coeff.raw,LinearEquiv.apply_symm_apply]
  rfl

theorem unary_exact (u : Letters k P.Idx) :
    Q.ev (unary (arrow P Q f).f u) = one f (P.ev u) :=
  Coeff.eval_unary _ _ (coeff f) _

theorem bijective : Function.Bijective (unary (arrow P Q f).f) := by
  have e : unary (arrow P Q f).f = ((P.ev.trans (one f)).trans Q.ev.symm).toLinearMap := by
    apply LinearMap.ext
    intro z
    apply Q.ev.injective
    rw [unary_exact]
    exact (Q.ev.apply_symm_apply _).symm
  rw [e]
  exact LinearEquiv.bijective _

#print axioms arrow
#print axioms real
#print axioms bijective
end Fixed
end HigherReconstruction.PeifferBar

