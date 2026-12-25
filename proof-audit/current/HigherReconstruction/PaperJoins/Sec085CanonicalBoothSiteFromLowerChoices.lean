import HigherReconstruction.NQBooth
import HigherReconstruction.PeifferPerfectPath

/-! The perfect world and its quotient model are not independent
Booth-site choices: use the given genuine perfect realization on the
actual derived quotient, then derive Keller from the same regular edge.
The remaining fields are literal categorical model choices and
universal properties on the SAME chosen singularity world. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Periodic.Cat Periodic.Cat.DG
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 225000
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  [Module k M] [IsScalarTower k R M] [Module.Finite R M]
variable (E : Equation k I R) (K : Cat.Perfect.{0,1} k) (m : Morse k)

structure ActualCanonicalBoothLowerChoices85 where
  sg : Cat.World.{0,1} k
  Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], sg.O
  image : ExactImage R sg.G Γ
  original : Models E sg Γ
  normalization : original.Normalization m
  f : (K.perf (full ((C R M).data k))).O → sg.O
  F : Cat.Functor (K.perf (full ((C R M).data k))).G sg.G f
  Q : (K.perf (full ((C R M).data k))).O
  gen : (K.perf (full ((C R M).data k))).G.Generator Q
  arrow : Strict (K.perf (full ((C R M).data k))).B sg.B F
  src : Edge (full ((C R M).data k)) ((K.perf (full ((C R M).data k))).B.endDG Q)
  column : sg.G.Iso (f Q)
    (@Γ (FreeComponent.Column R M) _ _ (ExactImage.finiteColumn R M)) 0
  shifts : (K.perf (full ((C R M).data k))).G.Shifts
  fill : sg.G.Fill
  descent : Descends (K.perf (full ((C R M).data k))).B (K.model (full ((C R M).data k))).W (K.model (full ((C R M).data k))).q (K.perf (full ((C R M).data k))).G.Intrinsic
    (sg.B.full (sg.G.thickOf (f Q)))
  ext : ExtendsTo (K.model (full ((C R M).data k))).W (K.model (full ((C R M).data k))).Z.B (K.model (full ((C R M).data k))).ι (sg.B.full (sg.G.thickOf (f Q)))

def ActualCanonicalBoothLowerChoices85.toSite
    (x : ActualCanonicalBoothLowerChoices85 (M:=M) E K m) :
    BoothSite E M K m where
  perf := K.perf (full ((C R M).data k))
  sg := x.sg
  Γ := x.Γ
  image := x.image
  original := x.original
  normalization := x.normalization
  model := K.model (full ((C R M).data k))
  f := x.f
  F := x.F
  Q := x.Q
  gen := x.gen
  arrow := x.arrow
  src := x.src
  column := x.column
  shifts := x.shifts
  fill := x.fill
  descent := x.descent
  ext := x.ext
  keller := fun _ => K.edge x.src

#print axioms ActualCanonicalBoothLowerChoices85.toSite
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
