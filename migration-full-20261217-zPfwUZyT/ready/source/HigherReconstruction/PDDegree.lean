import HigherReconstruction.PDCanonicalTensor

/-!
# A degree slice of a weak-dual complex is the weak dual of its test slice
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

variable {X Y T : Type u}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup T] [Module k T]
variable {A : Discrete k V} {B : Discrete k W} {C : Discrete k Z}

variable {D : Discrete k X} {E : Discrete k Y} {L : Discrete k T}

namespace Discrete
variable (A : Discrete k V)

def π (n : ℤ) : V →ₗ[k] ↥(A.C n) := (A.proj n).codRestrict _ (A.image n)

def restrictDegree (n : ℤ) : ↥(A.pc.C n) →ₗ[k] Dual k (A.C n) :=
  (transpose (A.C n).subtype).comp (A.pc.C n).subtype

def extendDegree (n : ℤ) : Dual k (A.C n) →ₗ[k] ↥(A.pc.C n) :=
  (transpose (A.π n)).codRestrict _ (by
    intro l m hm x hx
    have h : A.π n x = 0 := Subtype.ext (A.proj_ne hx hm)
    rw [transpose_apply,h,map_zero])

theorem slice_inv (n : ℤ) (l : Dual k (A.C n)) :
    A.restrictDegree n (A.extendDegree n l) = l := by
  ext x
  exact congrArg l (show A.π n x.val = x from Subtype.ext (A.proj_same x.property))

theorem slice_ret (n : ℤ) (l : A.pc.C n) : A.extendDegree n (A.restrictDegree n l) = l := by
  apply Subtype.ext;ext x
  exact (A.pc_mem.mp l.property x).symm

def sliceEquiv (n : ℤ) : ↥(A.pc.C n) ≃ₗ[k] Dual k (A.C n) :=
  LinearEquiv.ofLinear (A.restrictDegree n) (A.extendDegree n)
    (LinearMap.ext (A.slice_inv n)) (LinearMap.ext (A.slice_ret n))

def sliceTopology (n : ℤ) := TopologicalSpace.induced (A.pc.C n).subtype (weak k V)

theorem slice_equivalence_continuous (n : ℤ) :
    @Continuous _ _ (A.sliceTopology n) (weak k (A.C n)) (A.sliceEquiv n) ∧
    @Continuous _ _ (weak k (A.C n)) (A.sliceTopology n) (A.sliceEquiv n).symm := by
  letI := weak k V
  letI := weak k (A.C n)
  letI := A.sliceTopology n
  constructor
  · exact (transpose_continuous (A.C n).subtype).comp
      (continuous_induced_dom (f:=(A.pc.C n).subtype))
  · exact continuous_induced_rng.mpr (transpose_continuous (A.π n))

#print axioms sliceEquiv
#print axioms slice_equivalence_continuous
end Discrete
end HigherReconstruction.PCDual

