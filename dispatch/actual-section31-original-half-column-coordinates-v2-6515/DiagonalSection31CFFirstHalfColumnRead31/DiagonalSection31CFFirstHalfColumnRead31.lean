import HigherReconstruction.DiagonalSection31CFFirstFiniteColumn31
import HigherReconstruction.HHBarUnfoldLaurent

/-! Evaluate one uniform finite coefficient column at the actual half
exponents, and relabel it by the already present odd shift/double maps.
The scalar read uses the chosen original suspended word and exact output
period, not just a support implication or a reconstruction in another basis. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] {n : ℕ}
variable (P : Palette k I)

def printedCFFirstHalfColumn31 (w : Fin n → P.S × ℤ) :
    PrintedCFFirstFiniteColumn31 P (Fin n) →ₗ[k] Letters k (P.S × ℤ) :=
  koszulSign k (cross true P.g (List.ofFn w)) •
    (((shift (charge true (List.ofFn w))).comp HigherReconstruction.Characteristic.Unfold.double).comp
      (printedCFFirstFiniteEval31 P (fun i => ((w i).2:k)/2)))

theorem printedCFFirstHalfColumn_at31 (w : Fin n → P.S × ℤ)
    (F : PrintedCFFirstFiniteColumn31 P (Fin n)) (y : P.S × ℤ) :
    printedCFFirstHalfColumn31 P w F (y.1,2*y.2+charge true (List.ofFn w)) =
      koszulSign k (cross true P.g (List.ofFn w)) *
        MvPolynomial.eval (fun i => ((w i).2:k)/2) (F y) := by
  let r := charge true (List.ofFn w)
  let s := koszulSign k (cross true P.g (List.ofFn w))
  let x := printedCFFirstFiniteEval31 P (fun i => ((w i).2:k)/2) F
  have hs : Function.Injective (fun a : P.S × ℤ => (a.1,a.2+r)) := by
    intro a b h
    change (a.1,a.2+r) = (b.1,b.2+r) at h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by have hi := h.2; omega)
  have hd : Function.Injective (fun a : P.S × ℤ => (a.1,2*a.2)) := by
    intro a b h
    change (a.1,2*a.2) = (b.1,2*b.2) at h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by have hi := h.2; omega)
  have h₁ : shift r (HigherReconstruction.Characteristic.Unfold.double x) (y.1,2*y.2+r) = HigherReconstruction.Characteristic.Unfold.double x (y.1,2*y.2) := by
    simpa only [shift,Finsupp.lmapDomain_apply] using
      Finsupp.mapDomain_apply hs (HigherReconstruction.Characteristic.Unfold.double x) (y.1,2*y.2)
  have h₂ : HigherReconstruction.Characteristic.Unfold.double x (y.1,2*y.2) = x y := by
    simpa only [HigherReconstruction.Characteristic.Unfold.double,Finsupp.lmapDomain_apply] using Finsupp.mapDomain_apply hd x y
  calc
    _ = s * x y := by
      change (s • shift r (HigherReconstruction.Characteristic.Unfold.double x)) (y.1,2*y.2+r) = _
      rw [Finsupp.smul_apply,smul_eq_mul,h₁,h₂]
    _ = _ := congrArg (fun t : k => s*t)
      (printedCFFirstFiniteEval_at31 P (fun i => ((w i).2:k)/2) F y)

#print axioms printedCFFirstHalfColumn_at31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
