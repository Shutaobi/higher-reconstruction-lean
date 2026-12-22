import HigherReconstruction.HHAngularAxisLaurent
import HigherReconstruction.HHAngularAxisSection

/-! The actual signed HKR order, on every Laurent basis word. The
sign on a slot only sees the stripped exterior label: its 2m term
vanishes in the Koszul sign. This packages the original operators
as Laurent expressions, without replacing the HKR representative. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarMarked HigherReconstruction.BarDesuspension
open Laurent
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
variable (P : Palette k I)

def printedCFFirstCellFlags31 (r : ℤ) (c : Option I) (a : P.S) : List (Hit k I) :=
  [c.elim .logU .theta, .weight (koszulSign k (r * (-P.g a)))]

theorem printedCFFirstCellFlagsAt31 (r : ℤ) (c : Option I) (a : P.S) (e : ℤ) :
    signedRead P r c (NormalizedBar.norm (P.basic (a,e))) =
      incoming P (P.basic (a,e)) (printedCFFirstCellFlags31 P r c a) := by
  have hsign : r * (1 - (wt false P.g (a,e) + 1)) =
      r * (-P.g a) + 2*(-r*e) := by
    simp only [wt,step]
    ring
  rw [signedRead_raw P r c _ _ (grade_basic P (a,e)),hsign,
    HigherReconstruction.BarDesuspension.sign_even]
  cases c with
  | none =>
    change koszulSign k (r * (-P.g a)) • op P none (P.basic (a,e)) =
      koszulSign k (r * (-P.g a)) • euler P (P.basic (a,e))
    rw [Euler_op]
  | some i =>
    change koszulSign k (r * (-P.g a)) • op P (some i) (P.basic (a,e)) =
      koszulSign k (r * (-P.g a)) • Graph.diff k i (P.basic (a,e))
    rw [theta_op]

theorem printedCFFirstCellOrderLaurent31 (c : Fin n → Option I) (a : Fin n → P.S) :
    Row (Finset.univ : Finset (Fin n))
      (fun e => signedOrder P c (letterTensor (fun i => P.basic (a i,e i)))) := by
  let flags := fun i => printedCFFirstCellFlags31 P (later c i) (c i) (a i)
  have hu : (List.finRange n).toFinset = Finset.univ := by
    ext i
    simp
  have h := wedge_expr P flags (List.finRange n) (List.nodup_finRange n)
  rw [hu] at h
  have eq : (fun (e : Fin n → ℤ) => signedOrder P c (letterTensor (fun i => P.basic (a i,e i)))) =
      (fun (e : Fin n → ℤ) => Laurent.wedge P flags (List.finRange n) (fun i => period k (e i) • (a i).val)) := by
    funext e
    rw [ordered_apply,Laurent.wedge,List.ofFn_eq_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro i _
    have hi : P.basic (a i,e i) = period k (e i) • (a i).val := P.basic_eq (a i,e i)
    exact (printedCFFirstCellFlagsAt31 P (later c i) (c i) (a i) (e i)).trans
      (congrArg (fun y : Exterior k I => incoming P y (flags i)) hi)
  rw [eq]
  exact h.shift (fun i => (a i).val)

#print axioms printedCFFirstCellFlagsAt31
#print axioms printedCFFirstCellOrderLaurent31
end HigherReconstruction.ContactFormal.HKR.CF
