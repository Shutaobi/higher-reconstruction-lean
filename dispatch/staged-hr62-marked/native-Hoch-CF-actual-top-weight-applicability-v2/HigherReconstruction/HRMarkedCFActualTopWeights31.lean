import HigherReconstruction.HHAngularCFDictionary

/-! On the selected original CF table, the precise analytical input
from the published real configuration integral is equality of its
top-graph weights. The polynomial tensor signs and the finite sum are
already internal; arbitrary normalized first weights are not enough. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Unsuspend

open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.OddRoof.DiscChart

universe z z'
variable {K : Type z} {K' : Type z'} [Field K] [LinearOrder K] [Field K'] [LinearOrder K']
    {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    (A : Star.Analytic K k) (B : Star.Analytic K' k)
    (o : Weight.Labels I) (P : Palette k I)
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000

theorem originalCF_row9_eq_of_topWeights31
    (h : ∀ b m (s : Top b m),
      (A.volumes b m).weight (frame s) = (B.volumes b m).weight (frame s)) :
    row9 o P A.volumes = row9 o P B.volumes := by
  funext js w
  cases js with
  | nil => rfl
  | cons a l =>
    change P.basic.repr (sum9 o P (b:=l.length) (a::l).get w.get (A.volumes l.length w.length)) =
      P.basic.repr (sum9 o P (b:=l.length) (a::l).get w.get (B.volumes l.length w.length))
    apply congrArg (fun x => P.basic.repr x)
    unfold sum9
    refine Finset.sum_congr rfl ?_
    intro t _
    simp only [term9,h l.length w.length t.val.1]

theorem originalCF_component_eq_of_topWeights31
    (h : ∀ b m (s : Top b m),
      (A.volumes b m).weight (frame s) = (B.volumes b m).weight (frame s)) :
    component A o P = component B o P := by
  have e := originalCF_row9_eq_of_topWeights31 A B o P h
  funext js
  unfold component
  rw [e]

theorem originalCF_A5_of_topWeights31
    (h : ∀ b m (s : Top b m),
      (A.volumes b m).weight (frame s) = (B.volumes b m).weight (frame s))
    (published : PropositionA5 B o P) :
    PropositionA5 A o P := by
  unfold PropositionA5 at published ⊢
  rw [originalCF_component_eq_of_topWeights31 A B o P h]
  exact published

#print axioms originalCF_row9_eq_of_topWeights31
#print axioms originalCF_component_eq_of_topWeights31
#print axioms originalCF_A5_of_topWeights31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Unsuspend
