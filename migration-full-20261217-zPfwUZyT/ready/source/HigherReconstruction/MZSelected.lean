import HigherReconstruction.MSLeg
import HigherReconstruction.KEColumn
import HigherReconstruction.NQDepth

/-! Actual one-sided source with Takahashi on literal cokernels and
no guessed representative assignment or independent StableEnd. -/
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

structure BoothSite (E : Equation k I R) (M : Type) [AddCommGroup M] [Module R M]
    [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    (K : Cat.Perfect.{0,1} k) (m : Morse k) where
  perf : Cat.World.{0,1} k
  sg : Cat.World.{0,1} k
  Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], sg.O
  image : ExactImage R sg.G Γ
  original : Models E sg Γ
  normalization : original.Normalization m
  model : Cat.DG.Model perf.B
  f : perf.O → sg.O
  F : Cat.Functor perf.G sg.G f
  Q : perf.O
  gen : perf.G.Generator Q
  arrow : Strict perf.B sg.B F
  src : Edge (full ((C R M).data k)) (perf.B.endDG Q)
  column : sg.G.Iso (f Q)
    (@Γ (FreeComponent.Column R M) _ _ (ExactImage.finiteColumn R M)) 0
  shifts : perf.G.Shifts
  fill : sg.G.Fill
  descent : Descends perf.B model.W model.q perf.G.Intrinsic
    (sg.B.full (sg.G.thickOf (f Q)))
  ext : ExtendsTo model.W model.Z.B model.ι
    (sg.B.full (sg.G.thickOf (f Q)))
  keller : K.Keller model Q


structure Selected (E : Equation k I R) (M : Type) [AddCommGroup M] [Module R M]
    [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    (K : Cat.Perfect.{0,1} k) (m : Morse k) extends BoothSite E M K m where
  comparison : arrow.Comparison src

attribute [local instance] Original.add Original.mod Original.finite
  Common.add Common.mod Common.finite

namespace BoothSite
variable {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
  (a : BoothSite E M K m)

def realize (b : a.arrow.Comparison a.src) (order : Models.SupportOrder E a.sg a.Γ) : Original E M K m where
  V := FreeComponent.Column R M
  add := inferInstance
  mod := inferInstance
  finite := ExactImage.finiteColumn R M
  e := FreeComponent.evaluation R M
  perf := a.perf
  sg := a.sg
  Γ := a.Γ
  image := a.image
  original := a.original
  normalization := a.normalization
  rep := a.original.rep
  stable := a.original.stable a.image
  order := a.original.assigned_order order
  model := a.model
  f := a.f
  F := a.F
  Q := a.Q
  gen := a.gen
  arrow := a.arrow
  src := a.src
  comparison := b
  column := a.column
  shifts := a.shifts
  fill := a.fill
  descent := a.descent
  ext := a.ext
  keller := a.keller

end BoothSite

namespace Selected
variable {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
  (a : Selected E M K m)

variable [IsDomain R] [IsNoetherianRing R] (A : Order k R M)
  (ord : Models.Classification E a.sg a.Γ)

def named : Original E M K m :=
  a.toBoothSite.realize a.comparison (Models.order_of_cm E a.sg a.Γ A.base_depth ord)

theorem column_mark : (a.named A ord).e = FreeComponent.evaluation R M := rfl

theorem literal (y : a.sg.O) : (a.named A ord).rep.T y = (a.original.literal y).M := rfl

theorem designated : (a.named A ord).common.marked.singular = a.original.singular := rfl

theorem same_column : (a.named A ord).component.comparisonAt.arrow = a.arrow := rfl

end Selected
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.BoothSite
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Selected
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.BoothSite.realize
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Selected.named
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Selected.column_mark
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Selected.literal
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Selected.designated
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Selected.same_column
