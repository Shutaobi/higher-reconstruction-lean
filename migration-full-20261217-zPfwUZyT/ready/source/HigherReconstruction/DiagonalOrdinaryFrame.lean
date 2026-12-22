import HigherReconstruction.DiagonalOrdinarySeed
import HigherReconstruction.DiagonalKunnethFrame

/-!
# H(B) in its two genuine point-coordinate systems

The first samples the vacuum row of a cocycle, the second the top
column. Both detect boundaries by the proved CAR kernel computation.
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
open DiagonalTower DiagonalPoint DiagonalPowerBoxes
open DiagonalResidue
variable {b : I → P k I}
open DiagonalTensor
namespace Side
variable (h : ∀ i, constantCoeff (b i) = 0) (t : Side)
def frame : Data (ordinaryK b) (Address I t) where
  ev _ a := record b a
  finite n _ := by
    letI := Fintype.ofFinite (Address I t n)
    exact ⟨Finset.univ,fun i hi => (hi (Finset.mem_univ i)).elim⟩
  annihilate n x a := by
    change sample t (delta (D b) x.val) a.i a.q = 0
    rw [sample_boundary h t]
    rfl
  exactAt n x hx hz := by
    obtain ⟨w,hw,_⟩ := sample_exact b t n x hx (record_zero x hz)
    exact ⟨w,hw⟩

theorem frame_match : Matches (frame h t) (representatives h t) (Chain.id (ordinaryK b)) := by
  intro n i j
  change sample t ((representatives h t).term n j).val i.i i.q = _
  rw [representatives_sample]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl,if_pos rfl,AddMonoidAlgebra.single_apply,if_pos rfl]
  · rw [if_neg hij,if_neg (mt Address.ext hij)]
    rfl

theorem frame_spans : (representatives h t).Spans :=
  matches_span _ _ (frame_match h t)

#print axioms frame
#print axioms frame_match
#print axioms frame_spans
end Side
end
end HigherReconstruction.DiagonalOrdinary
