import HigherReconstruction.DiagonalOriginL
import HigherReconstruction.DiagonalPointQuasi

/-!
# Matrix tests computing the completed H(L)

After restriction to the closed point the point augmentation selects
one matrix coefficient per source unit. Its integer degree includes
the top exterior column, leaving a degree-zero Laurent parameter s.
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

def observe (x : (Lk hb).X n) (i j : Leg I) : mixedRing k :=
  originL k I (coeffs (x.val (units (S k I) I (i,j))) (floorIdx I) (ceilIdx I))

theorem observed_mono (x : (Lk hb).X n) (i j : Leg I) :
    Mono (n + shift first i + shift second j) (observe hb x i j) := by
  let A := DiagonalPoint.pairFrame (embed_split hb)
  have h : units (S k I) I (i,j) ∈ (Y hb).part (-(len I i - len I j)) := by
    rw [A.grade]
    exact basis_mem A.b A.w (i,j)
  have hm := x.property _ _ h (floorIdx I) (ceilIdx I)
  apply originL_mono
  rw [shift_first,shift_second]
  change Mono (_+weight _ (vacuum _) - weight _ (summit _)) _ at hm
  rw [vacuum_weight,summit_weight] at hm
  rw [show n + -len I i + (len I j - ↑(Fintype.card I)) =
    -(len I i - len I j) + n + 0 - ↑(Fintype.card I) by omega]
  exact hm

set_option maxHeartbeats 520000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem observed_boundary (h : ∀ i, constantCoeff (b i) = 0) (x : (Lk hb).X n) (i j : Leg I) :
    observe hb ((Lk hb).d n x) i j = 0 := by
  let z := units (S k I) I (i,j)
  have hx : smallL k I (((Lk hb).d n x).val z) = 0 := by
    change smallL k I (((Lc hb).d n x).val z) = 0
    rw [hom_apply,(smallL k I).map_sub,Y_small hb h,twist_map,
      smallL_linear _ _ (Y_small hb h z)]
    simp [twist]
  rw [observe,← change_coeffs]
  change coeffs (smallL k I (((Lk hb).d n x).val z)) (floorIdx I) (ceilIdx I) = 0
  rw [hx]
  simp [coeffs]

omit [Fintype I] in
theorem embed_zero {F : P k I} (h : constantCoeff F = 0) :
    constantCoeff (embedPotential F) = 0 := by
  rw [embedPotential,← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,
    h,map_zero]

set_option maxHeartbeats 640000 in
theorem observed_exact (h : constantCoeff F = 0) (x : (Lk hb).X (n+1))
    (hx : (Lk hb).d (n+1) x = 0) (hz : ∀ i j, observe hb x i j = 0) :
    ∃ y, (Lk hb).d n y = x := by
  let V := DiagonalPoint.probe (embed_split hb)
  have hk : ((pointMap (embed_split hb) (embed_zero h)).atObj V).app (n+1) x = 0 := by
    apply Subtype.ext
    apply (units (S k I) I).ext
    rintro ⟨i,j⟩
    change DiagonalPoint.read (embed_split hb) (x.val (units (S k I) I (i,j))) = 0
    rw [DiagonalPoint.read,corner,pair_test]
    exact (originL_iff _).mp (hz i j)
  obtain ⟨w,hw,_⟩ := (point_cover (embed_split hb) (embed_zero h) V).acyclic n x hx hk
  exact ⟨w,hw⟩

#print axioms observed_mono
#print axioms observed_boundary
#print axioms observed_exact
end
end HigherReconstruction.DiagonalOrdinary
