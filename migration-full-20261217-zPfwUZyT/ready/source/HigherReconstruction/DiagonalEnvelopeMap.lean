import HigherReconstruction.DiagonalTensorInduced
import HigherReconstruction.DiagonalEnvelopeProduct

/-! # The actual tensor-square inclusion of a dg subalgebra -/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open DiagonalRight DiagonalTower DiagonalTensor DiagonalDGA DiagonalWeights
open FormalDiagonalHessian
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {I : Type v} [Fintype I]
variable {b : I → P k I} {p q n : ℤ}

variable {A : DiagonalDGA.Algebra.{u,max u v} k}
    (α : Morphism (RingHom.id k) A (ordinaryAlgebra b))
    (hi : ∀ n, Function.Injective (α.f.app n))

namespace Envelope

def incl : Chain A.c (ordinaryK b) where
  app n := {
    toFun := α.f.app n
    map_add' := map_add _
    map_smul' c x := map_smul (α.f.app n) c x }
  comm := α.f.comm

def map : Chain (absolute A) (DiagonalOrdinary.absolute b) :=
  induced (incl α) (incl α)

theorem map_quasi₀ (h : Quasi α.f) : Quasi (incl α) := ⟨h.lift,h.detect⟩

include hi in
theorem map_injective (n : ℤ) : Function.Injective ((map α).app n) :=
  induced_injective (incl α) (incl α) hi hi n

theorem map_pure (i : Place n) (x : A.c.X i.p) (y : A.c.X i.q) :
    (map α).app n (simple A i x y) =
      DiagonalOrdinary.simple b i (α.f.app i.p x) (α.f.app i.q y) :=
  induced_pure (incl α) (incl α) i x y

def unit (A : DiagonalDGA.Algebra.{u,max u v} k) : (absolute A).X 0 :=
  simple A base A.u A.u

theorem map_one : (map α).app 0 (unit A) = absoluteUnit b := by
  rw [unit,map_pure]
  change DiagonalOrdinary.simple b base (α.f.app 0 A.u) (α.f.app 0 A.u) = _
  rw [α.one]
  rfl

theorem map_mul (e : p+q=n) (x : (absolute A).X p) (y : (absolute A).X q) :
    (map α).app n (absoluteMul A e x y) =
      DiagonalOrdinary.absoluteMul b e ((map α).app p x) ((map α).app q y) := by
  induction x using induction_space A.c A.c with
  | zero => rw [map_zero,LinearMap.zero_apply,map_zero,map_zero,map_zero,LinearMap.zero_apply]
  | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | basic i a c =>
    induction y using induction_space A.c A.c with
    | zero => rw [map_zero,map_zero,map_zero,map_zero]
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | basic j z w =>
      rw [absoluteMul_simple,twist_map,map_pure]
      erw [α.mul rfl a z,α.mul rfl w c]
      rw [map_pure,map_pure,DiagonalOrdinary.absoluteMul_simple]
      rfl

#print axioms map_injective
#print axioms map_one
#print axioms map_mul
end Envelope
end
end HigherReconstruction.DiagonalOrdinary
