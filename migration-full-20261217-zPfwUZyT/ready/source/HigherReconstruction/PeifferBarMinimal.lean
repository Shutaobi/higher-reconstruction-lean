import HigherReconstruction.PeifferBarDG

/-! # Minimal two-term A∞ models from every normalized Hochschild 3-cycle -/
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


def tri : (A × M) →ₗ[k] (A × M) →ₗ[k] (A × M) →ₗ[k] (A × M) where
  toFun x := LinearMap.mk₂ k (ternary a m x)
    (by intro y y' z; simp [ternary,(show a.Cycle m.val from m.property).add2])
    (by intro r y z; simp [ternary,(show a.Cycle m.val from m.property).smul2])
    (by intro y z z'; simp [ternary,(show a.Cycle m.val from m.property).add3])
    (by intro r y z; simp [ternary,(show a.Cycle m.val from m.property).smul3])
  map_add' x x' := by
    apply LinearMap.ext; intro y
    apply LinearMap.ext; intro z
    simp [ternary,(show a.Cycle m.val from m.property).add1]
  map_smul' r x := by
    apply LinearMap.ext; intro y
    apply LinearMap.ext; intro z
    simp [ternary,(show a.Cycle m.val from m.property).smul1]

theorem tri_apply (x y z : A × M) : tri a m x y z = ternary a m x y z := rfl

/-- Our bar convention: b₃(sx,sy,sz) = −s m₃(x,y,z) on degree zero. -/
def low : Coeff k (A × M) (A × M) where
  a := 0
  b := (product a).comp twist
  c := tri a (-m)

theorem low_c (x y z : A × M) : (low a m).c x y z = -tri a m x y z := by
  change ((0:A), -m.val x.1 y.1 z.1) = -((0:A),m.val x.1 y.1 z.1)
  simp

theorem low_b (x y : A × M) : (low a m).b x y = product a (twist (k:=k) x) y := rfl

omit [SMulCommClass C k M] in
theorem low_sign (x y : A × M) :
    twist (k:=k) (product a (twist (k:=k) x) y) = -product a x (twist (k:=k) y) := by
  simp [twist_apply,product_apply,add_comm]

theorem low_four (x y z w : A × M) :
    (low a m).c ((low a m).b x y) z w +
    (low a m).b ((low a m).c x y z) w +
    (low a m).c (twist (k:=k) x) ((low a m).b y z) w +
    (low a m).b (twist (k:=k) x) ((low a m).c y z w) +
    (low a m).c (twist (k:=k) x) (twist (k:=k) y) ((low a m).b z w) = 0 := by
  have ht : twist (k:=k) (tri a m x y z) = tri a m x y z := by
    simp [tri_apply,twist_apply,ternary]
  simp only [low_b,low_c,twist_twist,map_neg,ht,LinearMap.neg_apply]
  simp only [twist_parity, map_neg, LinearMap.neg_apply,neg_neg]
  have eq : tri a m (product a (TwoTerm.parity x) y) z w = ternary a m (product a x y) z w := rfl
  have eq' : tri a m (TwoTerm.parity x) (product a (TwoTerm.parity y) z) w =
      ternary a m x (product a y z) w := rfl
  have eq'' : tri a m (TwoTerm.parity x) (TwoTerm.parity y) (product a (TwoTerm.parity z) w) =
      ternary a m x y (product a z w) := rfl
  rw [eq,eq',eq'',tri_apply,tri_apply]
  have hz : product a x (ternary a m y z w) = product a (TwoTerm.parity x) (ternary a m y z w) := by
    simp [product_apply, ternary, TwoTerm.parity]
  rw [hz,← neg_zero (G := A × M),← source_four a m x y z w]
  abel

theorem low_squares : Coeff.Squares (low a m) where
  one x := rfl
  two x y := by simp [low]
  three x y z := by simp [low,low_sign,twist_twist,source_assoc]
  four := low_four a m

theorem low_weight : Weight P.g (Coeff.raw P P (low a m)) := by
  intro w ne
  match w with
  | [_] => simp [Coeff.raw,low]
  | [i,j] =>
    rw [Coeff.raw]
    apply P.weight
    cases i <;> cases j <;>
      simp [Chart.g,Chart.elt_left,Chart.elt_right,InDegree,low,product_apply,degree,twist_apply]
  | [i,j,l] =>
    rw [Coeff.raw]
    apply P.weight
    cases i <;> cases j <;> cases l <;> simp [Chart.g,Chart.elt_left,Chart.elt_right,
      InDegree,low_c,tri_apply,ternary,degree,(vanishes a m _ _).1,(vanishes a m _ _).2.1,
      (vanishes a m _ _).2.2]
  | _::_::_::_::_ => simp [Coeff.raw]

def source : Model k P.Idx A where
  g := P.g
  u := P.u
  m := Coeff.raw P P (low a m)
  proj := (LinearMap.fst k A M).comp P.ev.toLinearMap
  nonpos i := (P.two i).2
  grade := low_weight P a m
  unitGrade := P.gu
  unitUnary := by simp [Coeff.raw,low]
  unitLeft i := by
    apply P.ev.injective
    have eq : twist (k:=k) (unit : A × M) = -unit := by simp [twist_apply,unit]
    rw [Coeff.raw,LinearEquiv.apply_symm_apply,map_neg,P.elt_unit]
    change product a (twist (k:=k) unit) (P.elt i) = -P.elt i
    rw [eq,map_neg,LinearMap.neg_apply,(source_unit a _).1]
  unitRight i := by
    apply P.ev.injective
    rw [Coeff.raw,LinearEquiv.apply_symm_apply,map_smul,P.elt_unit]
    change product a (twist (k:=k) (P.elt i)) unit = koszulSign k (P.g i) • P.elt i
    rw [(source_unit a _).2,P.sign]
  unitHigher w mem len := by
    match w with
    | [] | [_] | [_,_] => simp at len
    | [i,j,l] =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with e|e|e <;> subst_vars <;> simp [Coeff.raw,low_c,tri_apply,Chart.elt_unit,
        (ternary_unit a m _ _).1,(ternary_unit a m _ _).2.1,(ternary_unit a m _ _).2.2]
    | _::_::_::_::_ => rfl
  projUnit := by change (P.elt P.u).1 = 1; rw [P.elt_unit];rfl
  projGrade i ne := by
    change (P.elt i).1 = 0
    by_contra hn
    exact ne ((P.elt_deg i).1 hn)
  projUnary i := by simp [Coeff.raw,low]
  projPair i j _ _ := by
    change (P.ev (Coeff.raw P P (low a m) [i,j])).1 = -((P.elt i).1 * (P.elt j).1)
    simp [Coeff.raw,low,product_apply,twist_apply]
  square := Coeff.square P (low a m) (low_squares a m) (low_weight P a m)

theorem isMinimal (i : P.Idx) : (source P a m).m [i] = 0 := by
  simp [source,Coeff.raw,low]

#print axioms low_four
#print axioms source
end HigherReconstruction.PeifferBar

