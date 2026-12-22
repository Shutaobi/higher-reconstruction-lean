import HigherReconstruction.OddRoofDRLiteralTaylorReadback

/-! Compare the *same* signed tensor map with the MC vertex formula by
all finite weight windows. This concerns evaluation, not curvature. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
open DiscChart Finset
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 135000
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W : ℕ} (T : Series P W)

def tensorRow (x : Weight.Pos k I W 1) (n : ℕ) : Arrays P :=
  ((Nat.factorial (n+1):k)⁻¹) • readTaylor T (fun _ : Fin (n+1) => 0) (fun _ => x)

theorem tensorRow_at (hs : Swap T) (x : Weight.Pos k I W 1) (n : ℕ) :
    tensorRow T x n = T.pointRow x.val n :=
  (readTaylor_repeated T hs x n).trans (summand_at T x.val n)

theorem tensor_evaluation_unique (hs : Swap T) (x : Weight.Pos k I W 1) (y : Arrays P) :
    (∀ m : ℕ, y - ∑ n ∈ range m, tensorRow T x n ∈ tail P .even (W:ℤ) ((m:ℤ)+1) 1) ↔
      y = T.star x.val := by
  have e : tensorRow T x = summand T x.val := funext (readTaylor_repeated T hs x)
  rw [e]
  exact evaluation_iff T x.property y

theorem tensor_evaluation (hs : Swap T) (x : Weight.Pos k I W 1) (m : ℕ) :
    T.star x.val - ∑ n ∈ range m, tensorRow T x n ∈ tail P .even (W:ℤ) ((m:ℤ)+1) 1 :=
  (tensor_evaluation_unique T hs x _).mpr rfl m

#print axioms tensorRow_at
#print axioms tensor_evaluation_unique
#print axioms tensor_evaluation
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
