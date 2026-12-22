import HigherReconstruction.UBAlgebra
import HigherReconstruction.UBQuasi

/-!
# Multiplicative, continuous quasi-isomorphisms on good truncations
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

namespace Data

/-- Direction convention: a morphism from S to R. -/
structure Hom (R : Data A) (S : Data B) where
  f : Chain B.pc A.pc
  cont : @Continuous _ _ (weak k W) (weak k V) f.f
  vertex : f.f S.e = R.e
  one : f.f S.one = R.one
  mult : ∀ x y, f.f (S.m.mul x y) = R.m.mul (f.f x) (f.f y)
  quasi : QuasiIso f

namespace Hom
variable {R : Data A} {S : Data B} (h : Hom R S)

def arrow : Morphism A B := Classical.choose (discrete_of_continuous h.f h.cont)

theorem arrow_pc : h.arrow.pc = h.f :=
  Classical.choose_spec (discrete_of_continuous h.f h.cont)

theorem square (x : Dual k B.quotient) :
    A.incl.f (h.arrow.tau.pc.f x) = h.f.f (B.incl.f x) :=
  (h.arrow.natural x).trans (by rw [h.arrow_pc])

def induced : R.truncated.Hom S.truncated where
  f := h.arrow.tau.pc
  cont := h.arrow.tau.pc_continuous
  vertex := by
    apply A.injective
    rw [h.square,S.vertex,R.vertex,h.vertex]
  mult := by
    intro x y
    apply A.injective
    rw [h.square,S.incl_mult,R.incl_mult,h.square,h.square,h.mult]

def change : Ordinary.PC.Change S.pc R.pc where
  hom := h.induced
  one := by
    change h.arrow.tau.pc.f S.unit.one = R.unit.one
    apply A.injective
    rw [h.square,R.unital,S.unital,h.one]
  quasi := by
    apply h.arrow.preserves
    rw [h.arrow_pc]
    exact h.quasi

#print axioms induced
#print axioms change

end Hom
end Data
end Unbounded
end HigherReconstruction.PCDual
