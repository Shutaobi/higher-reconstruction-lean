import HigherReconstruction.DiagonalObservedFrame
import HigherReconstruction.DiagonalObservedAction

/-!
# The quasi-isomorphism B ⊗ₖ Bᵒᵖ → L

The sign on a test depends on the channel being measured, rather than
on the input channel. It cancels on the unique nonzero channel.
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalRight DiagonalPhi
variable {F : P k I} {b : I → P k I} (hb : Splits F b)
open DiagonalTensor Side
open DiagonalPoint DiagonalResidue
variable {n : ℤ}

theorem read_twist (n : ℤ) (x : mixedRing k) (q r : ℤ) :
    twist n x q r = twist n (x q r) := by
  unfold twist
  split <;> rfl

variable (h : ∀ i, constantCoeff (b i) = 0)

def sources : ListOf (absolute b) (Bi I) :=
  product (representatives h first) (representatives h second)

set_option maxHeartbeats 560000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem matching_entry (v a : Bi I n) :
    entry hb v ((alpha hb).app n ((sources h).term n a)) = if v = a then 1 else 0 := by
  rw [entry_apply]
  change twist _ (observe hb ((alpha hb).app n (pure (ordinaryK b) (ordinaryK b) a.atPos
    ((representatives h first).term _ a.a) ((representatives h second).term _ a.c))) _ _ _ _) = _
  rw [alpha_pure,observe_cell,representatives_sample,representatives_sample,read_twist]
  by_cases hi : v.a.i = a.a.i
  · rw [if_pos hi]
    by_cases hj : v.c.i = a.c.i
    · rw [if_pos hj,independent,one_mul,AddMonoidAlgebra.single_apply]
      by_cases hp : a.a.q + a.c.q = v.a.q + v.c.q
      · rw [if_pos hp,AddMonoidAlgebra.single_apply]
        by_cases hq : a.c.q = v.c.q
        · have hh : v = a := Bi.loc_inj (show Bi.loc v = Bi.loc a by
            rw [Bi.loc,Bi.loc,hi,hj,hp,hq])
          rw [if_pos hq,if_pos hh,hh]
          exact Bi.signs_cancel a (1 : k)
        · rw [if_neg hq,if_neg (fun e => hq (congrArg (fun v : Bi I n => v.c.q) e.symm))]
          simp [twist]
      · rw [if_neg hp,if_neg (fun e => hp (congrArg (fun v : Bi I n => v.a.q+v.c.q) e.symm))]
        simp [twist]
    · rw [if_neg hj,if_neg (fun e => hj (congrArg (fun v : Bi I n => v.c.i) e))]
      simp [twist]
  · rw [if_neg hi,if_neg (fun e => hi (congrArg (fun v : Bi I n => v.a.i) e))]
    simp [twist]

theorem pair_match (h0 : constantCoeff F = 0) :
    Matches (completedFrame hb h0 h) (sources h) (alpha hb) :=
  fun _ => matching_entry hb h

include h in
theorem alpha_quasi_of_minimal (h0 : constantCoeff F = 0)
    (κ : FieldKunneth.{u,max u v} k) : Quasi (alpha hb) :=
  DiagonalTensor.compare κ _ _ (frame_spans h first) (frame_spans h second)
    (completedFrame hb h0 h) _ (pair_match hb h h0)

#print axioms matching_entry
#print axioms pair_match
#print axioms alpha_quasi_of_minimal
end
end HigherReconstruction.DiagonalOrdinary
