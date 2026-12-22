import HigherReconstruction.DiagonalAngularStarBinding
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

/- Signs from CF07 Appendix A.8, equation (9), BEFORE simplifying the
one-vertex graph to Appendix A.5.  We fix the increasing order of ground
vertices. Operators act right-to-left; when removing the j-th dual letter,
the earlier dual letters and the coefficient are still present. An edge
operator has degree −1, and crosses each later form of degree +1 once.
The Laurent coefficient, including an Euler u, has arbitrary degree a. -/
namespace Tau
def before (f : Fin n → ℤ) (j : Fin n) := ∑ i, if i < j then f i else 0
def after (f : Fin n → ℤ) (j : Fin n) := ∑ i, if j < i then f i else 0
def q (c : Fin n → Option I) (j : Fin n) := 1 - axisDegree (c j)
def γ (a : ℤ) (c : Fin n → Option I) := a + ∑ j, q c j

def operation (a : ℤ) (c : Fin n → Option I) (d : Fin n → ℤ) (j : Fin n) : ℤ :=
  axisDegree (c j)
    + (-axisDegree (c j)) * (a + before (q c) j + q c j + before d j)
    + (-(q c j)) * (a + before (q c) j)

def formCross (n : ℕ) : ℤ := ∑ j : Fin n, before (fun _ => 1) j

def original (a : ℤ) (c : Fin n → Option I) (d : Fin n → ℤ) : ℤ :=
  (γ a c - 1)*(n:ℤ) + (∑ j, operation a c d j) - formCross n + suspend d

theorem decompose (f : Fin n → ℤ) (j : Fin n) :
    (∑ i, f i) = before f j + f j + after f j := by
  have h : f j = ∑ i : Fin n, if i = j then f i else 0 := by simp
  rw [before,after,h]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy i j with h|h|h
  · simp [h,not_lt_of_ge h.le,ne_of_lt h]
  · subst i; simp
  · simp [h,not_lt_of_ge h.le,ne_of_gt h]

omit [DecidableEq I] [Fintype I] in
theorem edge (a : ℤ) (c : Fin n → Option I) (d : Fin n → ℤ) (j : Fin n) :
    (γ a c-1) + operation a c d j =
      2 * periodFlag (c j) + after (q c) j + before d j * (-axisDegree (c j)) := by
  rw [γ,operation,decompose _ j]
  have h : q c j = 1 - axisDegree (c j) := rfl
  rw [h]
  cases t : c j <;> simp only [axisDegree,periodFlag] <;> ring

theorem suffix_sum (c : Fin n → Option I) :
    ∑ j, after (q c) j = formCross n - CF.coord c := by
  rw [formCross,show (∑ j : Fin n, before (fun _ => 1) j) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then (1:ℤ) else 0 by
        unfold before; rw [Finset.sum_comm],coord_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [after,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i < j <;> simp [h,q]

omit [DecidableEq I] [Fintype I] in
theorem cross_sum (c : Fin n → Option I) (d : Fin n → ℤ) :
    ∑ j, before d j * (-axisDegree (c j)) = tensorCross c d := by
  rw [tensorCross,Finset.sum_comm (f:=fun i j => if i < j then d i * (-axisDegree (c j)) else 0)]
  apply Finset.sum_congr rfl
  intro j _
  rw [before,Finset.sum_mul]
  simp only [ite_mul,zero_mul]

theorem original_exact (a : ℤ) (c : Fin n → Option I) (d : Fin n → ℤ) :
    original a c d = 2 * upper c - CF.coord c + tensorCross c d + suspend d := by
  have h := congrArg (fun f : Fin n → ℤ => ∑ j, f j) (funext (edge a c d))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,suffix_sum,cross_sum] at h
  rw [original,mul_comm (γ a c-1),h,upper]
  ring

omit [CharZero k] in
theorem sign (a : ℤ) (c : Fin n → Option I) (d : Fin n → ℤ) :
    koszulSign k (original a c d) =
      koszulSign k (CF.coord c + tensorCross c d + suspend d) := by
  rw [original_exact]
  apply sign_congr
  unfold Int.ModEq
  omega

omit [CharZero k] in
theorem literal (a t : ℤ) (c : Fin n → Option I) (v : Vertex 0 n → B.S) :
    (decoration B c t).prefactor v =
      Weight.χ k t * koszulSign k (original a c (sizes B v)) := by
  rw [sign]
  rfl

#print axioms decompose
#print axioms edge
#print axioms original_exact
#print axioms sign
#print axioms literal
end Tau

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

