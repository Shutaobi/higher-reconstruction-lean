import HigherReconstruction.DiagonalResolutionNaturality
import HigherReconstruction.DiagonalActionHochschild
import HigherReconstruction.DiagonalLemma22

/-!
# Absolute comparison and characteristic for every K-injective model

An explicit comparison built with two nested resolutions canonically
gives a multiplicative k-linear comparison with the endomorphisms of
*any* K-injective resolution of the algebraic diagonal. Its characteristic
on the unit is unchanged, and the comparisons commute on the nose in
cohomology, not just up to an unspecified automorphism.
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
open DiagonalTensor
open DiagonalDGA DiagonalEnriched DiagonalComparison DiagonalClasses DiagonalEnd DiagonalResidue
variable [CharZero k] {F : P k I} {b : I → P k I} (hb : Splits F b)
open DiagonalAction
variable {n : ℤ}


open DiagonalClasses.Change DiagonalForms
variable {R : Resolution (regularL hb)} {U : Resolution ((dgAlpha hb).res R.J)}

theorem characteristic_move (W V : Resolution (diagonalModule hb)) (x : HH hb W n) :
    characteristic hb V n (move W V x) = characteristic hb W n x := by
  unfold characteristic
  rw [LinearMap.comp_apply,LinearMap.comp_apply]
  apply congrArg (onH (unbase b) n)
  exact move_act (M := diagonalModule hb) W V (X := ()) (n := n)
    (reduceCycle (constantMap k I) (bUnit hb)) x

variable [DecidableEq I] (a : KoszulResult hb R U) (W : Resolution (diagonalModule hb))

def absoluteAt (n : ℤ) : KH F n ≃+ HH hb W n :=
  (a.equiv n).trans (equivalence (hochschildResolution hb R U) W n).toAddEquiv

theorem absoluteAt_move (V : Resolution (diagonalModule hb)) (x : KH F n) :
    move W V (absoluteAt hb a W n x) = absoluteAt hb a V n x :=
  move_trans (hochschildResolution hb R U) W V (a.equiv n x)

theorem absoluteAt_linear (c : k) (x : KH F n) :
    absoluteAt hb a W n (constantMap k I c • x) = c • absoluteAt hb a W n x := by
  change equivalence (hochschildResolution hb R U) W n (a.equiv n (constantMap k I c • x)) = _
  rw [a.linear,map_smul]
  rfl

theorem absoluteAt_one : absoluteAt hb a W 0 (DiagonalForms.unit F) = idClass W.J := by
  change move (hochschildResolution hb R U) W (a.equiv 0 (DiagonalForms.unit F)) = _
  rw [a.one]
  exact move_one (hochschildResolution hb R U) W

theorem absoluteAt_mul {m : ℤ} (x : KH F n) (y : KH F m) :
    absoluteAt hb a W (n+m) (exterior F x y) =
      mult (absoluteAt hb a W n x) (absoluteAt hb a W m y) := by
  change move (hochschildResolution hb R U) W (a.equiv (n+m) (exterior F x y)) = _
  rw [a.product,move_mult]
  rfl

theorem absoluteAt_characteristic (x : cycles (DiagonalForms.complex F) n)
    (y : cycles ((probeH hb).c ()) 0) (hy : sendB hb 0 y = bUnit hb) :
    characteristic hb W n (absoluteAt hb a W n (cls (DiagonalForms.complex F) n x)) =
      cls (ordinaryK b) n (value hb (DiagonalForms.lifted F x) y) :=
  (characteristic_move hb (hochschildResolution hb R U) W _).trans
    (characteristic_koszul hb R U a x y hy)

#print axioms characteristic_move
#print axioms absoluteAt_move
#print axioms absoluteAt_linear
#print axioms absoluteAt_one
#print axioms absoluteAt_mul
#print axioms absoluteAt_characteristic
end
end HigherReconstruction.DiagonalOrdinary
