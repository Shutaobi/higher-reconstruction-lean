import HigherReconstruction.DiagonalDoubledProbe
import HigherReconstruction.HHBarCharUpperRetract
noncomputable section
namespace HigherReconstruction.PointRecovery
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA DiagonalRect
universe u
variable {A : Type u} [CommRing A] {p : Periodic A} {M N U V : Probe A p}
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
namespace Cones


/-- A closed arrow of degree 1, written without a shift. -/
structure Extension (U V : Probe A p) where
  f : U.space →ₗ[Periodic A] V.space
  grade : ∀ n x, x ∈ U.obj.part n → f x ∈ V.obj.part (n+1)
  anti : ∀ x, f (U.obj.D x) + V.obj.D (f x) = 0

namespace Extension
variable (e : Extension U V)

def data : Object A (Periodic A) (U.space × V.space) p where
  part n := (U.obj.part n).prod (V.obj.part n)
  D := (U.obj.D.comp (LinearMap.fst _ U.space V.space)).prod
    (e.f.comp (LinearMap.fst _ U.space V.space) + V.obj.D.comp (LinearMap.snd _ U.space V.space))
  homogeneous n x hx := ⟨U.obj.homogeneous _ _ hx.1,
    (V.obj.part (n+1)).add_mem (e.grade _ _ hx.1) (V.obj.homogeneous _ _ hx.2)⟩
  square x := by
    refine Prod.ext (U.obj.square x.1) ?_
    change e.f (U.obj.D x.1) + V.obj.D (e.f x.1 + V.obj.D x.2) = p • x.2
    rw [map_add,V.obj.square,← add_assoc,e.anti,zero_add]

def frame : DiagonalRect.Frame e.data where
  idx := U.frame.idx ⊕ V.frame.idx
  b := U.frame.b.prod V.frame.b
  w := Sum.elim U.frame.w V.frame.w
  grade n := by
    apply Submodule.ext
    intro x
    change x.1 ∈ U.obj.part n ∧ x.2 ∈ V.obj.part n ↔ _
    rw [U.frame.grade,V.frame.grade]
    constructor
    · rintro ⟨h,k⟩ (i|j)
      · rw [Module.Basis.prod_repr_inl]
        exact h i
      · rw [Module.Basis.prod_repr_inr]
        exact k j
    · intro h
      constructor
      · intro i
        have hi := h (.inl i)
        rw [Module.Basis.prod_repr_inl] at hi
        exact hi
      · intro j
        have hj := h (.inr j)
        rw [Module.Basis.prod_repr_inr] at hj
        exact hj

def join : Probe A p where
  space := U.space × V.space
  obj := e.data
  frame := e.frame

#print axioms join
end Extension

/-- Syntactic finite constructions in the thick closure of K.
The constructor for a split graded extension models a cone, with
the unshifted term written on the left of the graded direct sum. -/
inductive Generated (K : Probe A p) : Probe A p → Prop
  | start : Generated K K
  | shift {U} (n : ℤ) (h : Generated K U) : Generated K (U.shift n)
  | extension {U V} (e : Extension U V) (x : Generated K U) (y : Generated K V) :
      Generated K e.join
  | summand {U V} (e : Retract V U) (x : Generated K U) : Generated K V
#print axioms Generated
end Cones
end HigherReconstruction.PointRecovery
end
