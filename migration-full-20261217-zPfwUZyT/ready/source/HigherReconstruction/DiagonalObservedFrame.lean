import HigherReconstruction.DiagonalObservedL
import HigherReconstruction.DiagonalBiAddress

/-!
# Recovering H(L) by finitely supported double Laurent coefficients

The sign of graded right multiplication is folded into the coefficient
tests. Finite support uses finite matrix size and Laurent support twice.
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

set_option maxHeartbeats 520000 in
set_option synthInstance.maxHeartbeats 90000 in
def entryRaw (i j : Leg I) (q t : ℤ) : (Lk hb).X n →ₗ[k] k where
  toFun x := observe hb x i j q t
  map_add' x y := by
    unfold observe
    change originL k I (coeffs ((x.val+y.val) _) _ _) q t = _
    rw [LinearMap.add_apply,coeffs,LinearMap.add_apply,map_add,Finsupp.add_apply,
      (originL k I).map_add]
    rfl
  map_smul' c x := by
    unfold observe
    change originL k I (coeffs ((constantMap k I c • x.val) _) _ _) q t = c * _
    rw [LinearMap.smul_apply,originL_coeff,originL_coeff,← IsScalarTower.algebraMap_smul
      (S k I) (constantMap k I c),coeffs_smul,← smul_eq_mul,IsScalarTower.algebraMap_smul]
    change constantCoeff (constantMap k I c * _ : Coeff k I) t = _
    rw [map_mul,constantMap,RingHom.comp_apply,constantCoeff_C,← smul_eq_mul,
      IsScalarTower.algebraMap_smul]
    rfl

def entry (a : Bi I n) : (Lk hb).X n →ₗ[k] k :=
  if Bi.sign a % 2 = 0 then entryRaw hb a.a.i a.c.i (a.a.q+a.c.q) a.c.q
  else -entryRaw hb a.a.i a.c.i (a.a.q+a.c.q) a.c.q

theorem entry_apply (a : Bi I n) (x : (Lk hb).X n) :
    entry hb a x = twist (Bi.sign a) (observe hb x a.a.i a.c.i (a.a.q+a.c.q) a.c.q) := by
  unfold entry twist
  split <;> rfl

theorem entry_finite (x : (Lk hb).X n) :
    ∃ s : Finset (Bi I n), ∀ a, a ∉ s → entry hb a x = 0 := by
  let s : Finset (Location I) := Finset.univ.biUnion fun i : Leg I =>
    Finset.univ.biUnion fun j : Leg I => (observe hb x i j).support.biUnion fun q =>
      ((observe hb x i j) q).support.image fun t => (i,j,q,t)
  refine ⟨s.preimage Bi.loc Bi.loc_inj.injOn, ?_⟩
  intro a ha
  rw [entry_apply]
  suffices h : observe hb x a.a.i a.c.i (a.a.q+a.c.q) a.c.q = 0 by simp [h,twist]
  by_contra h
  apply ha
  rw [Finset.mem_preimage]
  refine Finset.mem_biUnion.mpr ⟨a.a.i,Finset.mem_univ _,?_⟩
  refine Finset.mem_biUnion.mpr ⟨a.c.i,Finset.mem_univ _,?_⟩
  refine Finset.mem_biUnion.mpr ⟨a.a.q+a.c.q,Finsupp.mem_support_iff.mpr ?_,?_⟩
  · intro he
    apply h
    rw [he]
    rfl
  · exact Finset.mem_image.mpr ⟨a.c.q,Finsupp.mem_support_iff.mpr h,rfl⟩

theorem recordL_zero (x : (Lk hb).X n) (h : ∀ a : Bi I n, entry hb a x = 0)
    (i j : Leg I) : observe hb x i j = 0 := by
  apply Finsupp.ext
  intro q
  by_cases hq : 2*q = n + shift first i + shift second j
  · apply Finsupp.ext
    intro t
    have hh := h (Bi.address i j q t hq)
    rw [entry_apply] at hh
    change twist _ (observe hb x i j (q-t+t) t) = 0 at hh
    rw [sub_add_cancel] at hh
    change observe hb x i j q t = 0
    unfold twist at hh
    split at hh <;> simpa using hh
  · exact observed_mono hb x i j q hq

def completedFrame (h0 : constantCoeff F = 0) (h : ∀ i, constantCoeff (b i) = 0) :
    Data (Lk hb) (Bi I) where
  ev _ a := entry hb a
  finite _ := entry_finite hb
  annihilate n x a := by
    rw [entry_apply,observed_boundary hb h]
    simp [twist]
  exactAt _ x hx hz := observed_exact hb h0 x hx (recordL_zero hb x hz)

#print axioms entry
#print axioms entry_finite
#print axioms recordL_zero
#print axioms completedFrame
end
end HigherReconstruction.DiagonalOrdinary
