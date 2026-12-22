import HigherReconstruction.DiagonalAngularStarTau
import HigherReconstruction.DiagonalAngularStarSchedule
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

namespace Tau
/- Degrees used in (9) are unsuspended. A slot may carry any Laurent
exponent. Unlike a claim on coordinate words, this controls every term
in the actual stable schedule on every input word. -/
theorem literal_internal (a t : ℤ) (c : Fin n → Option I) (w : Fin n → E B) :
    (decoration B c t).prefactor (signs B w) =
      Weight.χ k t * koszulSign k
        (original a c (fun i => Taylor.internal B false (w i))) := by
  rw [literal B a,sign,sign,CF.signs,CF.signs,← sum_sign,← sum_sign]
  apply congrArg (Weight.χ k t * ·)
  apply Finset.prod_congr rfl
  intro i _
  apply sign_congr
  change later c i * (1 - (B.g (w i).1 + 1)) ≡
    later c i * (1 - (B.g (w i).1 + 2*(w i).2 + 1)) [ZMOD 2]
  apply Int.ModEq.mul_left
  unfold Int.ModEq
  omega

def fromLabel : Label I → Option I
  | .exterior i => some i
  | _ => none

def flags (G : Decorated B 0 n) (i : Fin n) := fromLabel (G.label (.inr i))

omit [CharZero k] in
theorem read_flags (c : Fin n → Option I) (t : ℤ) :
    flags B (decoration B c t) = c := by
  funext i
  change fromLabel (arrow (c i)) = _
  cases c i <;> rfl

theorem schedule (js : Fin 1 → Weight.Key I) (w : Fin n → E B)
    (G : Decorated B 0 n) (hG : G ∈ (rows B o js n).map Subtype.val) :
    G.toGraph = graph n ∧
    G.prefactor (signs B w) = Weight.χ k (Cut.reorderEuler o (js 0)) *
      koszulSign k (original (aero (js 0)).1 (flags B G)
        (fun i => Taylor.internal B false (w i))) := by
  rw [raw_rows] at hG
  have h := raw_spec B o (js 0) n
  generalize js 0 = j at h hG ⊢
  generalize raw B o j.s j.e n = l at h hG
  cases h with
  | off _ _ _ => exact (List.not_mem_nil hG).elim
  | on m b =>
    obtain ⟨σ,_,rfl⟩ := List.mem_map.mp hG
    rw [read_flags]
    exact ⟨rfl,literal_internal B _ _ _ w⟩

#print axioms literal_internal
#print axioms read_flags
#print axioms schedule
end Tau

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

