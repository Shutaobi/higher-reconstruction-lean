import HigherReconstruction.DiagonalTraceChain
import HigherReconstruction.DiagonalScalarQuasi
import HigherReconstruction.DiagonalRightTransport
import HigherReconstruction.DiagonalComparisonProduct

/-!
# Actual right dg L-module augmentation to the ordinary B

The action is transported along supertrace. The next file checks its
restriction to the two uncompleted operators. This step already lets the
multiplicative ρ comparison use any K-injective replacement of B itself.
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalRight DiagonalPhi
variable [CharZero k] {F : P k I} {b : I → P k I} (hb : Splits F b)
open DiagonalEnriched DiagonalComparison

abbrev targetModule : ModuleR (L (embed_split hb)) :=
  restrict (DiagonalComparison.point (embed_split hb)) (rep (scalarTarget (embedPotential F)))

def changeAction : Transport (targetModule hb) (fun _ => B b) where
  e _ := traceEquiv hb
  comm _ := trace_comm hb

abbrev asL : ModuleR (L (embed_split hb)) := (changeAction hb).module

def projectL : Natural (evaluated (embed_split hb)) (targetModule hb) :=
  restrictNat (DiagonalComparison.point (embed_split hb)) (projection (embedPotential F))

def augment : Natural (evaluated (embed_split hb)) (asL hb) :=
  (changeAction hb).back.comp (projectL hb)

theorem augment_quasi : (augment hb).QuasiIso := by
  intro X
  exact (((changeAction hb).back_iso.quasi X).comp
    (projection_quasi (embedPotential F) (DiagonalComparison.point (embed_split hb))))

theorem augment_formula (n : ℤ) (x : (DiagonalPhi.phi (embed_split hb)).X n)
    (f : End (Coeff k I) I) :
    pairing (((augment hb).atObj ()).app n x).val f = read k I (x.val f) :=
  DFunLike.congr_fun (pair_decode (((projectL hb).atObj ()).app n x).val) f

def resolved (R : Resolution (asL hb)) : Resolution (evaluated (embed_split hb)) where
  J := R.J
  unit := R.unit.comp (augment hb)
  iso X := (R.iso X).comp (augment_quasi hb X)
  localizes := R.localizes

def through_B [DecidableEq I] (R : Resolution (asL hb))
    (h : DiagonalResidue.Nonlinear (embedPotential F))
    (extY : ThickYoneda (DiagonalComparison.point (embed_split hb)))
    (extH : RHomHocolim (L (embed_split hb))) :
    Multiplicative (embed_split hb) (resolved hb R) :=
  multiplicative _ _ h extY extH

#print axioms augment_quasi
#print axioms augment_formula
#print axioms through_B
end
end HigherReconstruction.DiagonalOrdinary
