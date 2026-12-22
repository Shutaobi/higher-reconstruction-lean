import HigherReconstruction.DiagonalBRTVFoldPartReducedMap31
import Mathlib.Algebra.Module.Projective

/-! Exactness of the actual reduced two-periodic free sequence. The
proof lifts to the original Fold parts, uses d₁d₀=d₀d₁=F and cancels F
there. It is not an axiom about a stabilized syzygy. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalOrdinary
open PointRecovery PointRecovery.Morita DiagonalRight Axis.MatrixBar.FirstJet
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (U : Probe (P k I) (curvature F))

def foldReducedDOne31 : (Fold.Row U (-1) → R) →ₗ[R] (Fold.Row U 0 → R) :=
  foldPartReducedMap31 s U (Fold.d₁ U)

def foldReducedDZero31 : (Fold.Row U 0 → R) →ₗ[R] (Fold.Row U (-1) → R) :=
  foldPartReducedMap31 s U (Fold.d₀ U)

theorem foldReducedDOneDZero31 (x : Fold.Row U 0 → R) :
    foldReducedDOne31 s U (foldReducedDZero31 s U x) = 0 := by
  obtain ⟨a,rfl⟩ := foldPartReduce31_onto s U 0 x
  unfold foldReducedDOne31 foldReducedDZero31
  rw [foldPartReducedMap31_read s U, foldPartReducedMap31_read s U, Fold.square]
  funext i
  change foldPartReduce31 s U 0 (F • a) i = (0 : R)
  rw [foldPartReduce31_smul, s.kill, zero_mul]

theorem foldReducedDZeroDOne31 (x : Fold.Row U (-1) → R) :
    foldReducedDZero31 s U (foldReducedDOne31 s U x) = 0 := by
  obtain ⟨a,rfl⟩ := foldPartReduce31_onto s U (-1) x
  unfold foldReducedDOne31 foldReducedDZero31
  rw [foldPartReducedMap31_read s U, foldPartReducedMap31_read s U, Fold.square']
  funext i
  change foldPartReduce31 s U (-1) (F • a) i = (0 : R)
  rw [foldPartReduce31_smul, s.kill, zero_mul]

theorem foldReducedEvenExact31 (hF : F ≠ 0) (x : Fold.Row U 0 → R)
    (hx : foldReducedDZero31 s U x = 0) :
    ∃ y : Fold.Row U (-1) → R, foldReducedDOne31 s U y = x := by
  obtain ⟨a,rfl⟩ := foldPartReduce31_onto s U 0 x
  unfold foldReducedDZero31 at hx
  rw [foldPartReducedMap31_read s U] at hx
  obtain ⟨v,hv⟩ := (foldPartReduce31_ker s U (-1) (Fold.d₀ U a)).mp hx
  have he : F • Fold.d₁ U v = F • a := by
    rw [← map_smul, hv, Fold.square]
  have h := foldPartF_smul_injective31 U 0 hF he
  refine ⟨foldPartReduce31 s U (-1) v, ?_⟩
  unfold foldReducedDOne31
  rw [foldPartReducedMap31_read s U, h]

theorem foldReducedOddExact31 (hF : F ≠ 0) (x : Fold.Row U (-1) → R)
    (hx : foldReducedDOne31 s U x = 0) :
    ∃ y : Fold.Row U 0 → R, foldReducedDZero31 s U y = x := by
  obtain ⟨a,rfl⟩ := foldPartReduce31_onto s U (-1) x
  unfold foldReducedDOne31 at hx
  rw [foldPartReducedMap31_read s U] at hx
  obtain ⟨v,hv⟩ := (foldPartReduce31_ker s U 0 (Fold.d₁ U a)).mp hx
  have he : F • Fold.d₀ U v = F • a := by
    rw [← map_smul, hv, Fold.square']
  have h := foldPartF_smul_injective31 U (-1) hF he
  refine ⟨foldPartReduce31 s U 0 v, ?_⟩
  unfold foldReducedDZero31
  rw [foldPartReducedMap31_read s U, h]

omit [Algebra k R] in
theorem foldReducedRowProjective31 (n : ℤ) : Module.Projective R (Fold.Row U n → R) := by
  classical
  letI : Module.Free R (Fold.Row U n → R) := Module.Free.of_basis (Pi.basisFun R _)
  infer_instance

#print axioms foldReducedDOneDZero31
#print axioms foldReducedDZeroDOne31
#print axioms foldReducedEvenExact31
#print axioms foldReducedOddExact31
#print axioms foldReducedRowProjective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
