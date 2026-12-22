import HigherReconstruction.NQDepth
import HigherReconstruction.DiagonalSelectedTwMarkedSupport

/-!
# The actual MCM assignments for Theorem 2.1 in arbitrary dimension
Every object is represented by the *chosen* cokernel for the original
equation. The support-classification input is used only on finite
modules of the stated depth or the zero module. Neither the comparison
at the closed point nor the depth of a cokernel is assumed.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
open Characteristic.K.HExt.Polar
open Periodic FiniteQuotient FiniteQuotient.Recognition.Periodic DiagonalRight
open Split.Direct
set_option maxRecDepth 15000
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 270000
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
  [DecidableEq I] [Fintype I] (E : Equation k I R)
  (Y : Cat.World.{0,1} k)
  (Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O)
local notation "P₀" => BRTV.Fibre.ofEquiv E.coords

def AtDepth (d : ℕ) (V : BRTV.Coh R) : Prop :=
  Subsingleton V.M ∨ Depth.AtLeast R V.M d

omit [DecidableEq I] [Fintype I] in
theorem cm_at {d : ℕ} (h : Depth.AtLeast R R d) (V : (BRTV.free E.F).Obj) :
    AtDepth d ((P₀).cokernel V) := by
  letI := ambientAlgebra E
  letI : Module R (Fold.cok V) := modR (hyp E) V
  letI : Module.Finite R (Fold.cok V) := finR (hyp E) V
  letI : IsScalarTower (MvPowerSeries I k) R (Fold.cok V) :=
    IsScalarTower.of_algebraMap_smul (act_eq (hyp E) (Fold.killed V))
  exact (originalFrame (hyp E) V).paired_cm h

/-- The single-generator instance of the support classification,
for ordinary finite CM modules instead of arbitrary objects of a
chosen enhancement. -/
def OnCM (d : ℕ) : Prop :=
  ∀ U V : BRTV.Coh R, AtDepth d U → AtDepth d V →
    (Y.G.thickOf (Γ U.M) (Γ V.M) ↔
    Support.nonfree R V.M ⊆ Support.nonfree R U.M)

omit [DecidableEq I] [Fintype I] in
theorem on_probes {d : ℕ} (h : Depth.AtLeast R R d) (t : OnCM Y Γ d) :
    SupportOrder E Y Γ :=
  fun U V => t _ _ (cm_at E h U) (cm_at E h V)

variable {E Y Γ} (p : Models E Y Γ)
    (im : ExactImage R Y.G Γ) (sign : Y.B.ConeConvention)
    {d : ℕ} (h : Depth.AtLeast R R d) (t : OnCM Y Γ d)

def chosenReps : Representatives p.singular where
  O := Y.O
  L := Y.G
  z := Y.B
  x := Γ (R ⧸ IsLocalRing.maximalIdeal R)
  rep := p.rep
  at_point := p.atResidue
  sign := sign
  stable := p.stable im
  order := p.assigned_order (on_probes E Y Γ h t)

theorem same_module_at (y : Y.O) :
    (p.chosenReps im sign h t).rep.T y = ((P₀).cokernel (p.probe y)).M := rfl

attribute [local instance] Representatives.enriched

theorem same_leg :
    (p.chosenReps im sign h t).at_point.identify = Route.forward p.inclusion := rfl

#print axioms cm_at
#print axioms on_probes
#print axioms chosenReps
#print axioms same_module_at
#print axioms same_leg
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end
