import HigherReconstruction.DiagonalProbeExact

/-!
# The first approximation of Δ: actual T₁ to a finite family of cones

Project onto Koszul degree zero, split the period axis of the exterior
target and reduce each row modulo I. No basis on the probe enters
the formula, nor does the choice of the splitting of F. The homogeneous
basis on the probe is needed only for the proof of quasi-isomorphism.
-/

namespace HigherReconstruction.DiagonalResidue
noncomputable section
open MvPowerSeries FormalDiagonalHessian CompletedDiagonalFormal CompletedDiagonalOperators
open DiagonalWeights DiagonalCurved DiagonalPowerBoxes DiagonalTower
open DiagonalRect DiagonalExterior DiagonalPhi DiagonalEnd ExteriorFiniteBasis
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [CharZero k]
    {M : Type (max u v)} [AddCommGroup M] [Module (S k I) M]
    [Module (Coeff k I) M] [IsScalarTower (Coeff k I) (S k I) M]
    {F : MvPowerSeries I (Periodic k)} (h : Nonlinear F)
    (U : Object (Coeff k I) (S k I) M (period * put (difference F))) [DecidableEq I]

abbrev KOne := koszul (hom U (diagonal F)) 0 (axes I)

def tensorToBlocks : Chain (KOne U) (blocks h U) where
  app n := ((toBlocks h U).app n).comp (aug0 _ 0 n (axes I))
  comm n f := by
    rw [LinearMap.comp_apply,(toBlocks h U).comm,LinearMap.comp_apply]
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [← map_sub,blocks_zero_iff]
    have he := aug0_d (hom U (diagonal F)) 0 n (axes I) f
    rw [axes_full] at he
    exact test_annihilates _ _ _ he

omit [IsScalarTower (Coeff k I) (S k I) M] in
theorem tensor_entry (n : ℤ) (f : (hom U (diagonal F)).X n) :
    (tensorToBlocks h U).app n ((entry _ 0 (axes I)).app n f) =
      (toBlocks h U).app n f := by
  change (toBlocks h U).app n (aug0 _ 0 n (axes I) _) = _
  rw [aug0_entry]

variable (a : Frame U)
include a

theorem tensor_kernel (n : ℤ) (f : (KOne U).X n) :
    (tensorToBlocks h U).app n f = 0 ↔
      (toBox (hom U (diagonal F)) 0 (axes I)).app n f = 0 := by
  let g := aug0 (hom U (diagonal F)) 0 n (axes I) f
  change (toBlocks h U).app n g = 0 ↔
    (reduce (hom U (diagonal F)) (axes I).toFinset 0).app n g = 0
  rw [blocks_kernel h U a,reduce_zero,axes_full]

theorem tensor_cover : Cover (tensorToBlocks h U) where
  onto n y := by
    obtain ⟨f,hf⟩ := blocks_surj h U a n y
    exact ⟨(entry _ 0 (axes I)).app n f,(tensor_entry h U n f).trans hf⟩
  acyclic n f hf h0 := by
    obtain ⟨g,hg,hk⟩ := (probe_cover F U a 0).acyclic n f hf
      ((tensor_kernel h U a _ _).mp h0)
    exact ⟨g,hg,(tensor_kernel h U a _ _).mpr hk⟩

theorem tensor_quasi : Quasi (tensorToBlocks h U) := (tensor_cover h U a).quasi

#print axioms tensorToBlocks
#print axioms tensor_entry
#print axioms tensor_cover
#print axioms tensor_quasi
end
end HigherReconstruction.DiagonalResidue
