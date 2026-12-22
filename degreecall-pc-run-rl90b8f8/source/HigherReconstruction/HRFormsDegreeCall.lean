import HigherReconstruction.HRFormsByFormula
import HigherReconstruction.OddRoofDRDegreeFixed
import HigherReconstruction.OddRoofDROperatorGrade
import HigherReconstruction.OddRoofDRSourceGrade

/-! Integer, not just parity, endpoint for the actual selected DGH input.
Each arity is a direct sum in degree; the parity is its induced sign.
Both literal coderivations have degree +1; the whole Taylor operator has
degree zero. No extra decomposition, preservation law or weak equivalence
is presumed in the internal application. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IntegerGrade
open DiscChart TargetAction InvariantCut Grid.Sym
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped DirectSum Classical
set_option Elab.async false
set_option maxHeartbeats 690000
set_option synthInstance.maxHeartbeats 155000

section
structure WholePieces (k : Type) [Field k] (G : ℤ → Type)
    [∀ p, AddCommGroup (G p)] [∀ p, Module k (G p)] : Prop where
  split : ∀ n : ℕ, Function.Bijective (mergePieces (k:=k) (n:=n) G)
  parity : ∀ (n : ℕ) (p : ℤ) (x : fixedPiece (k:=k) G n p),
    parityFixed G n x.val = Weight.χ k p • x.val

variable {k : Type} [Field k] (G : ℤ → Type)
  [∀ p, AddCommGroup (G p)] [∀ p, Module k (G p)]

theorem whole_pieces : WholePieces k G where
  split n := merge_bijective (k:=k) (n:=n) G
  parity _ _ x := fixedPiece_parity G x
end

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
  {P : Palette k I} {W : ℕ}
local notation "V₀" => Mixed.Grade k I W 1
local notation "V₁" => Degree P W
local notation "π₀" => IndexedTensor.projection (k:=k) (sourceFamily k I W)

structure IntegerPayload (o : Weight.Labels I) (T : Series P W) : Prop where
  sourcePieces : WholePieces k V₀
  targetPieces : WholePieces k V₁
  sourceParityAt : ∀ m : ℕ, SourcePair.parityFixed (k:=k) (I:=I) (W:=W) m =
    TargetInvariant.parityFixed V₀ m
  source : ∀ (p : ℤ) (x : sourceCarrier k I W),
    (∀ n, (π₀ n x).val ∈ componentSpace V₀ n p) → ∀ n,
      (π₀ n (sourceDifferential o x)).val ∈ componentSpace V₀ n (p+1)
  target : ∀ (p : ℤ) (x : Carrier P W),
    (∀ n, (projection P W n x).val ∈ componentSpace V₁ n p) → ∀ n,
      (projection P W n (totalDifferential P W x)).val ∈ componentSpace V₁ n (p+1)
  taylor : ∀ (m : ℕ) (p : ℤ) (x : sourceCarrier k I W),
    (∀ n, (x n).val ∈ componentSpace V₀ n p) →
      (projection P W m (canonicalTaylor T x)).val ∈ componentSpace V₁ m p

theorem integer_payload (o : Weight.Labels I) (T : Series P W) :
    IntegerPayload o T where
  sourcePieces := whole_pieces _
  targetPieces := whole_pieces _
  sourceParityAt m := source_parity_same (k:=k) (I:=I) (W:=W) m
  source _ x hx := source_grade o x hx
  target _ x hx := target_grade P W x hx
  taylor m p x hx := Taylor_total_grade T m p x hx

#print axioms whole_pieces
#print axioms integer_payload
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength.IntegerGrade
end

noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 690000
set_option synthInstance.maxHeartbeats 140000
set_option Elab.async false

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof
namespace PolyComparison.Flow
open Finset
open DiscChart
variable [CharZero k] {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
namespace Stage
namespace Shift.DR.FixedRoof
variable {M : ℤ} {j l : Side} {R : Module.End k (Arrays P)}

open Shift.Homogeneous.Simplex
open Simplicial

open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed
open LinearRoof
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {A : Star.Analytic K k}




open Shift.Homogeneous.Collector.TargetInvariant.SumLength.IntegerGrade

/-- Exact external specialization on the signed direct-sum model. The
conclusion mentions only a formula, not the internally defined action. -/
def FilteredDR22 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) (hw : 1<W) : Prop :=
  ∀ c : AngularCertificate A o P hw,
    IntegerPayload o ((Cubic.selected A o P).flow hw) →
    TensorTest ((Cubic.selected A o P).flow hw) c.swap c.core →
    ∃ g : Map (polyMC k o W) (hochMC P W),
      Reads o ((Cubic.selected A o P).flow hw) c.swap g ∧ Whitehead.Weak g

theorem filtered_DR_angular (hw : 1<W) (h : FilteredDR22 A o P hw) :
    AngularOnly A o P hw := by
  apply (by_formula_iff hw).mp
  intro c
  let T := (Cubic.selected A o P).flow hw
  exact h c (integer_payload o T) (tensor_test T c.swap c.core)

theorem filtered_weak_A5 (hw : 1<W) (a : Configuration.A5 A o P)
    (h : FilteredDR22 A o P hw) :
    Whitehead.Weak (angularMC A o P hw ((seven_iff_A5 A o P).mpr a)) :=
  angular_weak_A5 hw a (filtered_DR_angular hw h)

#print axioms FilteredDR22
#print axioms filtered_DR_angular
#print axioms filtered_weak_A5

end Shift.DR.FixedRoof
end Stage
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
end
