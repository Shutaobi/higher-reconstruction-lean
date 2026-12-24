import HigherReconstruction.PaperJoins.Sec033ActualStrictPeriodDGZigzagFoldsSameParityMaps

/-! An actual homogeneous unital algebra map is period-linear whenever
it sends the actual degree-two period element. This is an internal
multiplication identity, not a homology equality or choice of a scalar
mark. It will be applied to the literal original primitive End maps. -/
noncomputable section
namespace HigherReconstruction.DiagonalDGA
open HigherReconstruction.DiagonalTower
universe u v
variable {k : Type u} [Field k]
variable {A B : Algebra.{u,v} k}
set_option maxHeartbeats 650000

def actualPeriodElement33 (P : ActualPeriodicDG33 A) : A.c.X 2 :=
  P.period.up 0 A.u

private theorem actualPeriodUp_heq33 (P : ActualPeriodicDG33 A) {n m : ℤ} (e : n=m)
    {x : A.c.X n} {y : A.c.X m} (h : HEq x y) :
    HEq (P.period.up n x) (P.period.up m y) := by
  subst m
  exact heq_of_eq (congrArg (P.period.up n) (eq_of_heq h))

private theorem actualMulUnit_heq33 (n : ℤ) (x : A.c.X n) (m : ℤ) (e : n+0=m) :
    HEq (A.m e x A.u) x := by
  have hm : m=n := e.symm.trans (add_zero n)
  revert e
  subst m
  intro e
  have he : e=add_zero n := Subsingleton.elim _ _
  rw [he]
  exact heq_of_eq (A.unit x).2

theorem actualPeriodUp_mul_unit33 (P : ActualPeriodicDG33 A) (n : ℤ) (x : A.c.X n) :
    A.m (rfl : n+2=n+2) x (actualPeriodElement33 P)=P.period.up n x := by
  have e := P.mul_right n 0 x A.u
  have h := actualMulUnit_heq33 (A:=A) n x (n+0) rfl
  exact eq_of_heq (e.trans (actualPeriodUp_heq33 P (add_zero n) h))

theorem actualPeriodArrow_of_literal_element33 (P : ActualPeriodicDG33 A)
    (Q : ActualPeriodicDG33 B) (F : Morphism (RingHom.id k) A B)
    (h : F.f.app 2 (actualPeriodElement33 P)=actualPeriodElement33 Q)
    (n : ℤ) (x : A.c.X n) :
    F.f.app (n+2) (P.period.up n x)=Q.period.up n (F.f.app n x) := by
  rw [←actualPeriodUp_mul_unit33 P n x,F.mul,h,actualPeriodUp_mul_unit33]

def actualMarkedArrowOfPeriodElement33 (P : ActualPeriodicDG33 A) (Q : ActualPeriodicDG33 B)
    (F : Morphism (RingHom.id k) A B) (fq : Quasi F.f)
    (h : F.f.app 2 (actualPeriodElement33 P)=actualPeriodElement33 Q) :
    ActualPeriodMarkedArrow33 (⟨A,P⟩:ActualPeriodMarkedObject33 k)
      (⟨B,Q⟩:ActualPeriodMarkedObject33 k) :=
  ⟨F,fq,actualPeriodArrow_of_literal_element33 P Q F h⟩

#print axioms actualPeriodUp_mul_unit33
#print axioms actualPeriodArrow_of_literal_element33
#print axioms actualMarkedArrowOfPeriodElement33
end HigherReconstruction.DiagonalDGA
