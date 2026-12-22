import HigherReconstruction.KEFrame

/-! The free-component geometry at the literal fixed right e-column Λe. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open Periodic.Cat Periodic.Cat.DG
universe u v
set_option maxHeartbeats 1300000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 130000
variable {k T M V : Type u} [Field k] [CommRing T] [Algebra k T]
  [AddCommGroup M] [Module T M] [Module.Finite T M] [Module k M] [IsScalarTower k T M]
  [AddCommGroup V] [Module T V] [Module.Finite T V]

namespace FreeComponent
variable {K : Cat.Perfect.{u,v} k}

abbrev Column (T M : Type u) [CommRing T] [AddCommGroup M] [Module T M] :=
  ↥((C T M).cutE (Module.End T (T × M))ᵐᵒᵖ)

def evaluation (T M : Type u) [CommRing T] [AddCommGroup M] [Module T M] :
    Column T M ≃ₗ[T] (T × M) := (C T M).evalRegular

local instance : Module.Finite T (Column T M) := ExactImage.finiteColumn T M

abbrev AtColumn (K : Cat.Perfect.{u,v} k) (T M : Type u) [CommRing T] [Algebra k T]
    [AddCommGroup M] [Module T M] [Module.Finite T M] [Module k M] [IsScalarTower k T M] :=
  FreeComponent (k:=k) (T:=T) (M:=M) (V:=Column T M) K (evaluation T M)

variable (r : AtColumn K T M)

theorem actual_action (h : r.onCoefficients) (x : H (full ((C T M).data k)) 0) :
    r.sg.B.cohom (r.Γ M) (r.Γ M) 0
      (r.comparisonAt.target.equiv 0 (r.booth.xi.onH 0 x)) =
    r.image.stableClass ((actual k).symm (fullH0 ((C T M).data k) x)) :=
  r.zero_read h x

theorem actual_contraction :
    ∃ t ∈ r.sg.B.chain.raw.W (r.Γ T) (r.Γ T) (-1),
      r.sg.B.chain.d (r.Γ T) (r.Γ T) t = r.sg.B.chain.raw.one (r.Γ T) :=
  Interval.contractible r.sg.B _ r.free

#print axioms AtColumn
#print axioms actual_action
#print axioms actual_contraction
end FreeComponent
end HigherReconstruction.PeifferBar.Adjoined
