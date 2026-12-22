import HigherReconstruction.HRFormsReadWord
import HigherReconstruction.OddRoofDRLiteralTaylorTails

/-! The actual arity-one word read by the completed Ωₙ construction is
the first Taylor operator of the *same* selected angular flow. On every
positive homogeneous input it is the exact shifted signed HKR row;
no separate almost-equal cochain map is supplied. -/

noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Collector.TargetInvariant.SumLength
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]
variable {P : Palette k I} {W : ℕ}

theorem actualOmegaPositiveRead_one_signed31 (o : Weight.Labels I) (T : Series P W)
    (hs : Swap T) (h : T.SameFirst o) (p : ℤ) (x : Weight.space k I W (p+1) 1) :
    (positiveRead T (fun _ : Fin 1 => p) hs (by decide) (fun _ => x)).val =
      Cut.actualFirst P o W (p+1) x.val :=
  (readTaylor_one (p:=p) T hs (r:=1) le_rfl x).trans (shifted_single h le_rfl x)

open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed
open LinearRoof

universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (hw : 1 < W)

private theorem actualAngularSwapForOne31 (s : Seven (augment (Configuration.raw A o P)) o) :
    Swap ((Cubic.selected A o P).flow hw) :=
  ((dg_iff _ _).mpr (selected_dg A o P hw s)).1

theorem actualAngularOmegaPositiveRead_one_signed31
    (s : Seven (augment (Configuration.raw A o P)) o) (p : ℤ)
    (x : Weight.space k I W (p+1) 1) :
    (positiveRead ((Cubic.selected A o P).flow hw) (fun _ : Fin 1 => p)
      (actualAngularSwapForOne31 A o P hw s) (by decide) (fun _ => x)).val =
      Cut.actualFirst P o W (p+1) x.val :=
  actualOmegaPositiveRead_one_signed31 o _ _ (selected_first A o P hw) p x

#print axioms actualOmegaPositiveRead_one_signed31
#print axioms actualAngularOmegaPositiveRead_one_signed31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
