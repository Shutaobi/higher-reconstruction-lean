import HigherReconstruction.HRMarkedCFActualRefillHomogeneous31
import HigherReconstruction.HRMarkedCFActualFactorValues31

/-! Track both actual degrees after the whole ordered incoming row of a
genuine factor. This states the degrees of the inner output factors
that are the inputs to the later outer target path. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarCoderivation
open Motion.Stokes.Configuration
open Motion.Stokes.Configuration.OrderingSign
open scoped BigOperators Classical

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

theorem cfActualIncoming_hom31 (rs : List (Option I)) {x : Exterior k I}
    {d : Angle.Pair} (h : Angle.Hom x d) :
    Angle.Hom (Laurent.incoming P x (rs.map (fun r => (flag r).hit k)))
      (d+(rs.map (fun r => (flag r).shift)).sum) := by
  induction rs generalizing x d with
  | nil => simpa only [List.map_nil,List.sum_nil,add_zero] using h
  | cons r rs ih =>
    have hs := Angle.Hom.hit P h (flag r)
    change Angle.Hom
      (Laurent.incoming P (stepAt P r x) (rs.map (fun t => (flag t).hit k)))
      (d+((flag r).shift+(rs.map (fun t => (flag t).shift)).sum))
    rw [← add_assoc]
    exact ih hs

def cfActualFactorTargetDegree31 {a m : ℕ} (T : Factor a m) (c : T.Axis → Option I)
    (d : Fin a ⊕ Fin m → Angle.Pair) (v : Fin a ⊕ Fin m) : Angle.Pair :=
  d v + ((cfActualFactorColourList31 T c v).map (fun r => (flag r).shift)).sum

theorem cfActualFactorTargetRead_hom31 {a m : ℕ} (T : Factor a m) (c : T.Axis → Option I)
    (x : Inputs (Fin a ⊕ Fin m) k I) (d : Fin a ⊕ Fin m → Angle.Pair)
    (hx : ∀ v, Angle.Hom (x v) (d v)) (v : Fin a ⊕ Fin m) :
    Angle.Hom (cfActualFactorTargetRead31 P T c x v)
      (cfActualFactorTargetDegree31 T c d v) :=
  cfActualIncoming_hom31 P _ (hx v)

#print axioms cfActualIncoming_hom31
#print axioms cfActualFactorTargetRead_hom31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
