import HigherReconstruction.PaperJoins.Sec033ActualDegreeTwoPeriodFoldQuasiComplex
import HigherReconstruction.DiagonalMoritaPath

/-! The literal marked integer DG algebra folded to parity 0/1.
Its multiplication is the same original multiplication, using u⁻¹
only in the odd-odd product. Multiplication by u is central and
commutes the original differential: precisely the given base-ring action,
not a cohomology-level marking. -/
noncomputable section
namespace HigherReconstruction.DiagonalDGA
open HigherReconstruction.DiagonalTower
open HigherReconstruction.DiagonalWeights
universe u v
variable {k : Type u} [Field k] {A B : Algebra.{u,v} k}
set_option maxHeartbeats 1200000

structure ActualPeriodicDG33 (A : Algebra.{u,v} k) where
  period : ActualDegreeTwoPeriod33 A.c
  mul_left : ∀ p q (x : A.c.X p) (y : A.c.X q),
    HEq (A.m (rfl : (p+2)+q=(p+2)+q) (period.up p x) y)
      (period.up (p+q) (A.m (rfl : p+q=p+q) x y))
  mul_right : ∀ p q (x : A.c.X p) (y : A.c.X q),
    HEq (A.m (rfl : p+(q+2)=p+(q+2)) x (period.up q y))
      (period.up (p+q) (A.m (rfl : p+q=p+q) x y))

def foldDegree33 : Bool → ℤ
  | false => 0
  | true => 1

def foldParitySum33 : Bool → Bool → Bool
  | false,b => b
  | true,false => true
  | true,true => false

def actualFoldMul33 (P : ActualPeriodicDG33 A) :
    (a b : Bool) → A.c.X (foldDegree33 a) → A.c.X (foldDegree33 b) →
      A.c.X (foldDegree33 (foldParitySum33 a b))
  | false,false => fun x y => A.m rfl x y
  | false,true => fun x y => A.m rfl x y
  | true,false => fun x y => A.m rfl x y
  | true,true => fun x y => (P.period.up 0).symm (A.m rfl x y)

def actualFoldDiff33 (P : ActualPeriodicDG33 A) :
    (a : Bool) → A.c.X (foldDegree33 a) → A.c.X (foldDegree33 (!a))
  | false => P.period.evenDiff
  | true => P.period.oddDiff

theorem actualFoldMul_add_left33 (P : ActualPeriodicDG33 A) (a b : Bool)
    (x x' : A.c.X (foldDegree33 a)) (y : A.c.X (foldDegree33 b)) :
    actualFoldMul33 P a b (x+x') y = actualFoldMul33 P a b x y+actualFoldMul33 P a b x' y := by
  cases a <;> cases b <;> simp [actualFoldMul33,map_add,LinearMap.add_apply]

theorem actualFoldMul_add_right33 (P : ActualPeriodicDG33 A) (a b : Bool)
    (x : A.c.X (foldDegree33 a)) (y y' : A.c.X (foldDegree33 b)) :
    actualFoldMul33 P a b x (y+y') = actualFoldMul33 P a b x y+actualFoldMul33 P a b x y' := by
  cases a <;> cases b <;> simp [actualFoldMul33]

theorem actualFoldMul_smul_left33 (P : ActualPeriodicDG33 A) (a b : Bool)
    (r : k) (x : A.c.X (foldDegree33 a)) (y : A.c.X (foldDegree33 b)) :
    actualFoldMul33 P a b (r • x) y = r • actualFoldMul33 P a b x y := by
  cases a <;> cases b <;> simp [actualFoldMul33,map_smul,LinearMap.smul_apply]

theorem actualFoldMul_smul_right33 (P : ActualPeriodicDG33 A) (a b : Bool)
    (r : k) (x : A.c.X (foldDegree33 a)) (y : A.c.X (foldDegree33 b)) :
    actualFoldMul33 P a b x (r • y) = r • actualFoldMul33 P a b x y := by
  cases a <;> cases b <;> simp [actualFoldMul33]

theorem actualFoldMul_unit33 (P : ActualPeriodicDG33 A) (a : Bool) (x : A.c.X (foldDegree33 a)) :
    HEq (actualFoldMul33 P false a A.u x) x ∧ HEq (actualFoldMul33 P a false x A.u) x := by
  cases a <;> exact ⟨heq_of_eq (A.unit x).1,heq_of_eq (A.unit x).2⟩

/-- Associativity in the actual folded algebra. The mixed cases are
proved by re-inserting u and using the original homogeneous
associativity and central-period linearity, not asserted as a new algebra
structure. -/
theorem actualFoldMul_assoc33 (P : ActualPeriodicDG33 A) (a b c : Bool)
    (x : A.c.X (foldDegree33 a)) (y : A.c.X (foldDegree33 b)) (z : A.c.X (foldDegree33 c)) :
    HEq (actualFoldMul33 P (foldParitySum33 a b) c (actualFoldMul33 P a b x y) z)
      (actualFoldMul33 P a (foldParitySum33 b c) x (actualFoldMul33 P b c y z)) := by
  cases a <;> cases b <;> cases c
  · exact heq_of_eq (A.assoc rfl rfl x y z)
  · exact heq_of_eq (A.assoc rfl rfl x y z)
  · exact heq_of_eq (A.assoc rfl rfl x y z)
  · apply heq_of_eq
    apply (P.period.up 0).injective
    change P.period.up 0 ((P.period.up 0).symm (A.m rfl (A.m rfl x y) z)) =
      P.period.up 0 (A.m rfl x ((P.period.up 0).symm (A.m rfl y z)))
    have R : A.m rfl x (P.period.up 0 ((P.period.up 0).symm (A.m rfl y z))) =
      P.period.up 0 (A.m rfl x ((P.period.up 0).symm (A.m rfl y z))) :=
      eq_of_heq (P.mul_right 0 0 x ((P.period.up 0).symm (A.m rfl y z)))
    rw [LinearEquiv.apply_symm_apply] at R
    rw [LinearEquiv.apply_symm_apply,←R]
    exact A.assoc rfl rfl x y z
  · exact heq_of_eq (A.assoc rfl rfl x y z)
  · apply heq_of_eq
    exact congrArg (P.period.up 0).symm (A.assoc rfl rfl x y z)
  · apply heq_of_eq
    apply (P.period.up 0).injective
    change P.period.up 0 (A.m rfl ((P.period.up 0).symm (A.m rfl x y)) z) =
      P.period.up 0 ((P.period.up 0).symm (A.m rfl x (A.m rfl y z)))
    have L : A.m rfl (P.period.up 0 ((P.period.up 0).symm (A.m rfl x y))) z =
      P.period.up 0 (A.m rfl ((P.period.up 0).symm (A.m rfl x y)) z) :=
      eq_of_heq (P.mul_left 0 0 ((P.period.up 0).symm (A.m rfl x y)) z)
    rw [LinearEquiv.apply_symm_apply] at L
    rw [←L,LinearEquiv.apply_symm_apply]
    exact A.assoc rfl rfl x y z
  · apply heq_of_eq
    apply (P.period.up 1).injective
    change P.period.up 1 (A.m rfl ((P.period.up 0).symm (A.m rfl x y)) z) =
      P.period.up 1 (A.m rfl x ((P.period.up 0).symm (A.m rfl y z)))
    have L : A.m rfl (P.period.up 0 ((P.period.up 0).symm (A.m rfl x y))) z =
      P.period.up 1 (A.m rfl ((P.period.up 0).symm (A.m rfl x y)) z) :=
      eq_of_heq (P.mul_left 0 1 ((P.period.up 0).symm (A.m rfl x y)) z)
    have R : A.m rfl x (P.period.up 0 ((P.period.up 0).symm (A.m rfl y z))) =
      P.period.up 1 (A.m rfl x ((P.period.up 0).symm (A.m rfl y z))) :=
      eq_of_heq (P.mul_right 1 0 x ((P.period.up 0).symm (A.m rfl y z)))
    rw [LinearEquiv.apply_symm_apply] at L R
    rw [←L,←R]
    exact A.assoc rfl rfl x y z

/-- The four genuine folded Leibniz identities. These are precisely the
super DGA sign convention, with transported u factors in odd products. -/
theorem actualFoldLeibniz00_33 (P : ActualPeriodicDG33 A) (x y : A.c.X 0) :
    P.period.evenDiff (actualFoldMul33 P false false x y) =
      (show A.c.X 1 from actualFoldMul33 P true false (P.period.evenDiff x) y) +
      (show A.c.X 1 from actualFoldMul33 P false true x (P.period.evenDiff y)) := by
  simpa [actualFoldMul33,ActualDegreeTwoPeriod33.evenDiff,twist] using A.leibniz rfl x y

theorem actualFoldLeibniz01_33 (P : ActualPeriodicDG33 A) (x : A.c.X 0) (y : A.c.X 1) :
    P.period.oddDiff (actualFoldMul33 P false true x y) =
      (show A.c.X 0 from actualFoldMul33 P true true (P.period.evenDiff x) y) +
      (show A.c.X 0 from actualFoldMul33 P false false x (P.period.oddDiff y)) := by
  apply (P.period.up 0).injective
  change P.period.up 0 ((P.period.up 0).symm (A.c.d 1 (A.m rfl x y))) =
    P.period.up 0 ((P.period.up 0).symm (A.m rfl (A.c.d 0 x) y)+
      (show A.c.X 0 from A.m rfl x ((P.period.up 0).symm (A.c.d 1 y))))
  rw [LinearEquiv.apply_symm_apply,map_add,LinearEquiv.apply_symm_apply]
  have R : A.m rfl x (P.period.up 0 ((P.period.up 0).symm (A.c.d 1 y))) =
    P.period.up 0 (A.m rfl x ((P.period.up 0).symm (A.c.d 1 y))) :=
      eq_of_heq (P.mul_right 0 0 x ((P.period.up 0).symm (A.c.d 1 y)))
  rw [LinearEquiv.apply_symm_apply] at R
  rw [←R]
  simpa [twist] using A.leibniz rfl x y

theorem actualFoldLeibniz10_33 (P : ActualPeriodicDG33 A) (x : A.c.X 1) (y : A.c.X 0) :
    P.period.oddDiff (actualFoldMul33 P true false x y) =
      (show A.c.X 0 from actualFoldMul33 P false false (P.period.oddDiff x) y) -
      (show A.c.X 0 from actualFoldMul33 P true true x (P.period.evenDiff y)) := by
  apply (P.period.up 0).injective
  change P.period.up 0 ((P.period.up 0).symm (A.c.d 1 (A.m rfl x y))) =
    P.period.up 0 ((show A.c.X 0 from A.m rfl ((P.period.up 0).symm (A.c.d 1 x)) y) -
      (P.period.up 0).symm (A.m rfl x (A.c.d 0 y)))
  rw [LinearEquiv.apply_symm_apply,map_sub,LinearEquiv.apply_symm_apply]
  have L : A.m rfl (P.period.up 0 ((P.period.up 0).symm (A.c.d 1 x))) y =
    P.period.up 0 (A.m rfl ((P.period.up 0).symm (A.c.d 1 x)) y) :=
      eq_of_heq (P.mul_left 0 0 ((P.period.up 0).symm (A.c.d 1 x)) y)
  rw [LinearEquiv.apply_symm_apply] at L
  rw [←L]
  simpa [twist,sub_eq_add_neg] using A.leibniz rfl x y

theorem actualFoldLeibniz11_33 (P : ActualPeriodicDG33 A) (x y : A.c.X 1) :
    P.period.evenDiff (actualFoldMul33 P true true x y) =
      (show A.c.X 1 from actualFoldMul33 P false true (P.period.oddDiff x) y) -
      (show A.c.X 1 from actualFoldMul33 P true false x (P.period.oddDiff y)) := by
  apply (P.period.up 1).injective
  change P.period.up 1 (A.c.d 0 ((P.period.up 0).symm (A.m rfl x y))) =
    P.period.up 1 ((show A.c.X 1 from A.m rfl ((P.period.up 0).symm (A.c.d 1 x)) y) -
      (show A.c.X 1 from A.m rfl x ((P.period.up 0).symm (A.c.d 1 y))))
  have D : A.c.d 2 (P.period.up 0 ((P.period.up 0).symm (A.m rfl x y))) =
      P.period.up 1 (A.c.d 0 ((P.period.up 0).symm (A.m rfl x y))) :=
    eq_of_heq (P.period.commute 0 ((P.period.up 0).symm (A.m rfl x y)))
  have L : A.m rfl (P.period.up 0 ((P.period.up 0).symm (A.c.d 1 x))) y =
    P.period.up 1 (A.m rfl ((P.period.up 0).symm (A.c.d 1 x)) y) :=
      eq_of_heq (P.mul_left 0 1 ((P.period.up 0).symm (A.c.d 1 x)) y)
  have R : A.m rfl x (P.period.up 0 ((P.period.up 0).symm (A.c.d 1 y))) =
    P.period.up 1 (A.m rfl x ((P.period.up 0).symm (A.c.d 1 y))) :=
      eq_of_heq (P.mul_right 1 0 x ((P.period.up 0).symm (A.c.d 1 y)))
  rw [LinearEquiv.apply_symm_apply] at D L R
  rw [←D,map_sub,←L,←R]
  simpa [twist,sub_eq_add_neg] using A.leibniz rfl x y

#print axioms actualFoldMul_assoc33
#print axioms actualFoldLeibniz00_33
#print axioms actualFoldLeibniz01_33
#print axioms actualFoldLeibniz10_33
#print axioms actualFoldLeibniz11_33
end HigherReconstruction.DiagonalDGA
