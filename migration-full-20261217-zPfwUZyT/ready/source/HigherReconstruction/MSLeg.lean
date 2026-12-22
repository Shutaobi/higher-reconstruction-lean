import HigherReconstruction.MRFree
import HigherReconstruction.MNOriginal

/-!
# Only one copy of the chosen enhancement and one cokernel rule

Do not take the coverings, the vanishing of the free summand, the
shifts/cones of the singular target or its idempotent completeness
as new inputs to the full-order application. Keep the stated enhanced
Booth comparison at the original column and the two actual universal
properties (quotient and extension) on that component. The ordinary
triangle filling axiom remains separately typed: compatibility of the
third vertex of a cone alone does not imply a given triangle morphism.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Periodic.Cat Periodic.Cat.DG
set_option maxRecDepth 15000
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 225000
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  [Module k M] [IsScalarTower k R M] [Module.Finite R M]

structure Original (E : Equation k I R) (M : Type) [AddCommGroup M] [Module R M]
    [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    (K : Cat.Perfect.{0,1} k) (m : Morse k) where
  V : Type
  [add : AddCommGroup V]
  [mod : Module R V]
  [finite : Module.Finite R V]
  e : V ≃ₗ[R] (R × M)
  perf : Cat.World.{0,1} k
  sg : Cat.World.{0,1} k
  Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], sg.O
  image : ExactImage R sg.G Γ
  original : Models E sg Γ
  normalization : original.Normalization m
  rep : Cat.Rep k R sg.O
  stable : rep.StableEnd sg.G
  order : rep.Takahashi sg.G
  model : Cat.DG.Model perf.B
  f : perf.O → sg.O
  F : Cat.Functor perf.G sg.G f
  Q : perf.O
  gen : perf.G.Generator Q
  arrow : Strict perf.B sg.B F
  src : Edge (full ((C R M).data k)) (perf.B.endDG Q)
  comparison : arrow.Comparison src
  column : sg.G.Iso (f Q) (Γ V) 0
  shifts : perf.G.Shifts
  fill : sg.G.Fill
  descent : Descends perf.B model.W model.q perf.G.Intrinsic
    (sg.B.full (sg.G.thickOf (f Q)))
  ext : ExtendsTo model.W model.Z.B model.ι
    (sg.B.full (sg.G.thickOf (f Q)))
  keller : K.Keller model Q

attribute [local instance] Original.add Original.mod Original.finite
  Common.add Common.mod Common.finite

namespace Original
variable {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
  (a : Original E M K m)

def component : FreeComponent K a.e where
  perf := a.perf
  sg := a.sg
  Γ := a.Γ
  image := a.image
  reps := a.original.representatives
  free := a.original.free a.image
  shifts := a.original.shifts
  cones := a.original.cones a.normalization.cones
  model := a.model
  f := a.f
  F := a.F
  Q := a.Q
  gen := a.gen
  arrow := a.arrow
  src := a.src
  comparison := a.comparison
  column := a.column
  universal := ⟨a.shifts,a.original.complete,a.fill,a.descent,a.ext⟩
  keller := a.keller

def common : Common E M K m where
  V := a.V
  add := a.add
  mod := a.mod
  finite := a.finite
  e := a.e
  free := a.component
  comparison := a.original
  rep := a.rep
  stable := a.stable
  order := a.order
  norm := a.normalization

theorem marked_singularity : a.common.marked.singular = a.original.singular := rfl

theorem marked_embedding :
    a.common.marked.original.identify = PointRecovery.Morita.Route.forward a.original.inclusion := rfl

theorem marked_regular : a.common.free.comparisonAt.arrow = a.arrow := rfl

end Original
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Original
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Original.component
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Original.common
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Original.marked_singularity
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Original.marked_embedding
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Original.marked_regular
