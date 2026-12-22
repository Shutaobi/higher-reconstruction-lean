import HigherReconstruction.DiagonalOrdinaryAddress
import HigherReconstruction.DiagonalTracePairing

/-!
# Actual closed representatives of the two H(B) coordinate bases

Start with a signed-position matrix unit times u^q, then correct its
differential inside the CAR kernel, preserving the chosen coefficient.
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
variable {t : Side} {n : ℤ} (a : Address I t n)

def seed (k : Type*) [Field k] (a : Address I t n) : ordinary k I :=
  (AddMonoidAlgebra.single a.q (1 : P k I)) • units (Target k I) I (row t a.i,col t a.i)

theorem seed_wt : wt n (seed k a) := by
  intro i j
  change Mono (n+len I i-len I j) (coeffs (seed k a) i j)
  rw [seed,coeffs_smul,coeffs_unit]
  split
  · rename_i h
    rw [h.1,h.2,mul_one,add_sub_assoc]
    exact Mono.single _ _ a.balance
  · rw [mul_zero]; exact Mono.zero _

theorem sample_seed (i : Leg I) : sample t (seed k a) i =
    if i = a.i then AddMonoidAlgebra.single a.q 1 else 0 := by
  rw [sampled,seed,coeffs_smul,coeffs_unit]
  have h : (t.row i = t.row a.i ∧ t.col i = t.col a.i) ↔ i = a.i := by
    cases t <;> simp [row,col]
  rw [if_congr h rfl rfl]
  split
  · rw [mul_one,origin_single,map_one]
  · rw [mul_zero,map_zero]

set_option synthInstance.maxHeartbeats 90000 in
theorem sample_boundary (h : ∀ i, constantCoeff (b i) = 0) (t : Side)
    (x : ordinary k I) (i : Leg I) : sample t (delta (D b) x) i = 0 := by
  rw [sampled,← small_entry,small_boundary h]
  simp [coeffs]

theorem sample_sub (t : Side) (x y : ordinary k I) (i : Leg I) :
    sample t (x-y) i = sample t x i - sample t y i := by
  rw [sampled,sampled,sampled,coeffs,LinearMap.sub_apply,map_sub,Finsupp.sub_apply,
    (origin k I).map_sub]

variable (h : ∀ i, constantCoeff (b i) = 0)
include h

theorem corrected : ∃ x : (ordinaryK b).X n, (ordinaryK b).d n x = 0 ∧
    ∀ i, sample t x.val i = if i = a.i then AddMonoidAlgebra.single a.q 1 else 0 := by
  let z : (unrestrict b).X n := ⟨seed k a,seed_wt a⟩
  obtain ⟨w,hw,hw0⟩ := sample_exact b t n ((unrestrict b).d n z) ((unrestrict b).dd n z)
    (sample_boundary h t z.val)
  refine ⟨z-w,?_,?_⟩
  · change (unrestrict b).d n (z-w) = 0
    rw [map_sub,hw,sub_self]
  · intro i
    rw [Submodule.coe_sub,sample_sub,hw0,sub_zero]
    exact sample_seed a i

def representatives (h : ∀ i, constantCoeff (b i) = 0) (t : Side) : ListOf (ordinaryK b) (Address I t) where
  term _ a := (corrected a h).choose
  closed _ a := (corrected a h).choose_spec.1

theorem representatives_sample (i : Leg I) :
    sample t ((representatives h t).term n a).val i =
      if i = a.i then AddMonoidAlgebra.single a.q 1 else 0 :=
  (corrected a h).choose_spec.2 i

#print axioms corrected
#print axioms representatives_sample
end Side
end
end HigherReconstruction.DiagonalOrdinary
