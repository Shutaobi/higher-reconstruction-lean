import HigherReconstruction.UBCoproduct
import HigherReconstruction.UBTopology
import HigherReconstruction.OGChain

/-!
# Good truncation as a unital dg algebra with a specified closed idempotent

Only the original (possibly unbounded) dg algebra laws are given. The
restriction of multiplication to the completed tensor of the truncation
and the two distinguished elements are constructed.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X Y : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
namespace Unbounded


variable {A : Space k V} {B : Space k W}

namespace Space
variable (A) (l : Dual k V) (h : l∈A.pc.C 0) (g : A.pc.d l=0)

def cycleLift : Dual k A.quotient := Classical.choose ((A.image_zero l).mpr ⟨h,g⟩)

theorem cycle_grade : A.cycleLift l h g ∈ A.tau.pc.C 0 :=
  (Classical.choose_spec ((A.image_zero l).mpr ⟨h,g⟩)).1

theorem cycle_incl : A.incl.f (A.cycleLift l h g) = l :=
  (Classical.choose_spec ((A.image_zero l).mpr ⟨h,g⟩)).2

end Space

structure Data (A : Space k V) where
  m : Coproduct A
  assoc : ∀ x y z, m.mul (m.mul x y) z = m.mul x (m.mul y z)
  e : Dual k V
  grade : e∈A.pc.C 0
  closed : A.pc.d e=0
  idem : m.mul e e=e
  one : Dual k V
  one_grade : one∈A.pc.C 0
  one_closed : A.pc.d one=0
  left : ∀ x, m.mul one x=x
  right : ∀ x, m.mul x one=x

namespace Data
variable (D : Data A)

theorem prod_incl (x y : Dual k A.quotient) :
    A.incl.f (D.m.tau.pc.f (pairing x y)) = D.m.mul (A.incl.f x) (A.incl.f y) :=
  D.m.tau_formula x y

def truncated : AlgebraData A.tau where
  μ := D.m.tau.pc
  continuous := D.m.tau.pc_continuous
  assoc := by
    intro x y z
    apply A.injective
    rw [D.prod_incl, D.prod_incl, D.prod_incl, D.prod_incl, D.assoc]
  e := A.cycleLift D.e D.grade D.closed
  grade := A.cycle_grade _ _ _
  closed := by
    apply A.injective
    rw [A.incl.comm,A.cycle_incl,D.closed,map_zero]
  idem := by
    apply A.injective
    rw [D.prod_incl,A.cycle_incl,D.idem]

theorem vertex : A.incl.f D.truncated.e = D.e := A.cycle_incl D.e D.grade D.closed

theorem incl_mult (x y : Dual k A.quotient) :
    A.incl.f (D.truncated.μ.f (pairing x y)) = D.m.mul (A.incl.f x) (A.incl.f y) :=
  D.prod_incl x y

def unit : D.truncated.pointed.UnitAt where
  one := A.cycleLift D.one D.one_grade D.one_closed
  grade := A.cycle_grade _ _ _
  left := by
    intro x
    apply A.injective
    rw [D.truncated.mul_eq,D.incl_mult,A.cycle_incl,D.left]
  right := by
    intro x
    apply A.injective
    rw [D.truncated.mul_eq,D.incl_mult,A.cycle_incl,D.right]

theorem unital : A.incl.f D.unit.one = D.one := A.cycle_incl D.one D.one_grade D.one_closed

def pc : Ordinary.PC k := ⟨Cell.of A.tau,D.truncated,D.unit⟩

#print axioms truncated
#print axioms unit
#print axioms pc

end Data
end Unbounded
end HigherReconstruction.PCDual
