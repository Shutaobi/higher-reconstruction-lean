import HigherReconstruction.OddRoofDRFormsPositive
import HigherReconstruction.OddRoofDRLiteralTaylorTails

/-! The actual singleton row on every original filtered cochain tail.
The same quasi-isomorphism witnesses both its untruncated coefficient
and all the native finite-window projections; no quasi-isomorphism of
those individual quotient windows is asserted. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.DiagonalTower (Chain Quasi)
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open Collector.TargetInvariant.SumLength
open scoped BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W : ℕ} {o : Weight.Labels I}

theorem everyRead_nativeSingletonWindows31 (T : Series P W) (hs : Swap T)
    (h : EveryRead T o) {r : ℤ} (hr : 1 ≤ r) :
    ∃ f : Chain (source k I W r) (target P .even (W:ℤ) r),
      Quasi f ∧ ∀ (p : ℤ) (x : Weight.space k I W (p+1) r),
        let d : Fin 1 → ℤ := fun _ => p
        let v : ∀ i, Full k I W d i := fun _ => liftToOne (p:=p) hr x
        let y := positiveRead T d hs (Nat.zero_lt_succ 0) v
        y.val = (f.app p x).val ∧ ∀ m : ℕ,
          (coded T d (Nat.zero_lt_succ 0)).raw m
            (fun i => Weight.window k I W (d i+1) m (v i)) =
          (layer P .even (W:ℤ) ((∑ i, d i)+1) m).mkQ y := by
  obtain ⟨f, hf, he⟩ := h r hr
  refine ⟨f, hf, ?_⟩
  intro p x d v y
  exact ⟨(he p x).1.symm, fun m => coded_read T d hs (Nat.zero_lt_succ 0) v m⟩

#print axioms everyRead_nativeSingletonWindows31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
