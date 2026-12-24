import HigherReconstruction.HHAngularCFRaw9
import HigherReconstruction.HHAngularAxisLaurent
import Mathlib.Algebra.Polynomial.Roots

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical BigOperators
section polynomial
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

/-- Finite vector-valued *univariate polynomial of degree at most d*, with
actual `Polynomial k` scalar factors; no interpolation witness is assumed. -/
inductive actualPeriodPolynomialBound31 (k V : Type) [Field k] [AddCommGroup V] [Module k V]
    (d : ℕ) : (ℤ→V) → Prop where
  | atom (p : Polynomial k) (hp : p.natDegree≤d) (v : V) :
      actualPeriodPolynomialBound31 k V d (fun t => p.eval (t:k) • v)
  | add {f g : ℤ→V} : actualPeriodPolynomialBound31 k V d f →
      actualPeriodPolynomialBound31 k V d g →
      actualPeriodPolynomialBound31 k V d (fun t => f t+g t)

private theorem actual_period_bound_widen31 {r d : ℕ} {f : ℤ→V}
    (h : actualPeriodPolynomialBound31 k V r f) (hd : r≤d) : actualPeriodPolynomialBound31 k V d f := by
  induction h with
  | atom p hp v => exact .atom p (hp.trans hd) v
  | add _ _ a b => exact .add a b

private theorem actual_period_bound_coordinate31 {d : ℕ} {f : ℤ→V}
    (h : actualPeriodPolynomialBound31 k V d f) :
    actualPeriodPolynomialBound31 k V (d+1) (fun t => (t:k) • f t) := by
  induction h with
  | atom p hp v =>
    have hl : ((Polynomial.X:Polynomial k)*p).natDegree≤d+1 := by
      calc
        _ ≤ (Polynomial.X:Polynomial k).natDegree+p.natDegree := Polynomial.natDegree_mul_le
        _ ≤ d+1 := by rw [Polynomial.natDegree_X]; omega
    have h' := actualPeriodPolynomialBound31.atom ((Polynomial.X:Polynomial k)*p) hl v
    simpa only [Polynomial.eval_mul,Polynomial.eval_X,smul_smul] using h'
  | add _ _ a b =>
    simpa only [smul_add] using actualPeriodPolynomialBound31.add a b

end polynomial

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
def native_raw_ground_hits31 (P : Palette k I) (l : List (Option I)) (x : Exterior k I) :
    Exterior k I := HigherReconstruction.ContactFormal.HKR.CF.Laurent.incoming P x (l.map fun h => (flag h).hit k)

def original_ground_u_count31 : List (Option I)→ℕ
  | [] => 0
  | none::l => original_ground_u_count31 l+1
  | some _::l => original_ground_u_count31 l

private theorem native_hits_add31 (P : Palette k I) (l : List (Option I)) (a b : Exterior k I) :
    native_raw_ground_hits31 P l (a+b)=native_raw_ground_hits31 P l a+native_raw_ground_hits31 P l b := by
  induction l generalizing a b with
  | nil => rfl
  | cons c l ih =>
    change native_raw_ground_hits31 P l (((flag c).hit k).act P (a+b)) =
      native_raw_ground_hits31 P l (((flag c).hit k).act P a)+
      native_raw_ground_hits31 P l (((flag c).hit k).act P b)
    rw [map_add,ih]

private theorem native_hits_smul31 (P : Palette k I) (l : List (Option I)) (b : k) (a : Exterior k I) :
    native_raw_ground_hits31 P l (b • a)=b • native_raw_ground_hits31 P l a := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih =>
    change native_raw_ground_hits31 P l (((flag c).hit k).act P (b • a)) =
      b • native_raw_ground_hits31 P l (((flag c).hit k).act P a)
    rw [map_smul,ih]

/-- For the genuine ordered ordinary/exterior flags of a CF graph, strip
the single ground Fourier shift. The *actual resulting vector* is a global
polynomial in the integral input Fourier exponent, of degree at most the
number of incoming ordinary arrows. Negative powers, an arbitrary starting
exterior value, repeated arrows, and all relative placements of theta flags
are included. In particular, no commutation of theta and du is postulated. -/
theorem original_CF_physical_ground_incoming_bounded_by_du_arrows31
    (P : Palette k I) (l : List (Option I)) (x : Exterior k I) :
    actualPeriodPolynomialBound31 k (Exterior k I) (original_ground_u_count31 l)
      (fun t : ℤ => period k (-t) • native_raw_ground_hits31 P l (period k t • x)) := by
  induction l generalizing x with
  | nil =>
    have same (t : ℤ) : period k (-t) • native_raw_ground_hits31 P [] (period k t • x)=x := by
      change period k (-t) • (period k t • x)=x
      rw [←mul_smul,periods,neg_add_cancel,show period k 0=1 from rfl,one_smul]
    have a := actualPeriodPolynomialBound31.atom (1:Polynomial k) (show (1:Polynomial k).natDegree≤0 by simp) x
    simpa only [same,Polynomial.eval_one,one_smul,original_ground_u_count31] using a
  | cons c l ih =>
    cases c with
    | some i =>
      have e (t : ℤ) : native_raw_ground_hits31 P (some i::l) (period k t • x) =
          native_raw_ground_hits31 P l (period k t • D k i x) := by
        change native_raw_ground_hits31 P l (D k i (period k t • x))=_
        exact congrArg (native_raw_ground_hits31 P l) ((Graph.diff k i).map_smul (period k t) x)
      simpa only [e,original_ground_u_count31] using ih (D k i x)
    | none =>
      have e (t : ℤ) :
          period k (-t) • native_raw_ground_hits31 P (none::l) (period k t • x)=
            period k (-t) • native_raw_ground_hits31 P l (period k t • du P x) +
            (t:k) • (period k (-t) • native_raw_ground_hits31 P l (period k t • (period k (-1) • x))) := by
        change period k (-t) • native_raw_ground_hits31 P l ((du P ^ 1) (period k t • x))=_
        have shifted : period k (t-1) • x = period k t • (period k (-1) • x) := by
          simp only [←mul_smul,periods,sub_eq_add_neg]
        rw [pow_one,du_shift,shifted,native_hits_add31,native_hits_smul31,smul_add,
          smul_comm (period k (-t)) (t:k)]
      have base := actual_period_bound_widen31 (ih (du P x)) (Nat.le_succ _)
      have linear := actual_period_bound_coordinate31 (ih (period k (-1) • x))
      simpa only [e,original_ground_u_count31] using actualPeriodPolynomialBound31.add base linear

#print axioms original_CF_physical_ground_incoming_bounded_by_du_arrows31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
