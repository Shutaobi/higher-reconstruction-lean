import HigherReconstruction.HHBarCharHomotopy
import HigherReconstruction.DiagonalOrdinaryProduct
import HigherReconstruction.DiagonalOrdinarySeed

/-!
# The actual stabilized point and reduction criterion

On ordinaryK b, vanishing of all reduced entries kills cohomology.
The proof uses the actual CAR sampling kernel, not an abstract faithfulness
assumption. This criterion also compares any two closed representatives.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}

open DiagonalPoint DiagonalResidue

theorem origin_exact {n : ℤ} (x : (ordinaryK b).X (n+1))
    (hx : (ordinaryK b).d (n+1) x = 0) (h : small k I x.val = 0) :
    ∃ y : (ordinaryK b).X n, (ordinaryK b).d n y = x := by
  have s (i : Leg I) : Side.sample Side.first x.val i = 0 := by
    rw [Side.sampled,← small_entry,h]
    simp [coeffs]
  obtain ⟨y,e,_⟩ := Side.sample_exact b Side.first n x hx s
  exact ⟨y,e⟩

theorem origin_compare {n : ℤ} (x y : (ordinaryK b).X (n+1))
    (hx : (ordinaryK b).d (n+1) x = 0) (hy : (ordinaryK b).d (n+1) y = 0)
    (h : small k I x.val = small k I y.val) :
    ∃ z : (ordinaryK b).X n, (ordinaryK b).d n z = x-y := by
  apply origin_exact
  · rw [map_sub,hx,hy,sub_zero]
  · change small k I (x.val-y.val) = 0
    rw [map_sub,h,sub_self]

theorem origin_iff (minimal : ∀ i, constantCoeff (b i) = 0) {n : ℤ}
    (x y : (ordinaryK b).X (n+1)) (hx : (ordinaryK b).d (n+1) x = 0)
    (hy : (ordinaryK b).d (n+1) y = 0) :
    (∃ z : (ordinaryK b).X n, (ordinaryK b).d n z = x-y) ↔
      small k I x.val = small k I y.val := by
  refine ⟨?_,origin_compare x y hx hy⟩
  rintro ⟨z,hz⟩
  have hd : delta (D b) z.val = x.val-y.val := congrArg Subtype.val hz
  have h := small_boundary minimal z.val
  rw [hd,map_sub,sub_eq_zero] at h
  exact h

def coord (k : Type*) [Field k] (i : I) : Target k I :=
  AddMonoidAlgebra.single 0 (X i)

def row (k : Type*) [Field k] (I : Type*) [Fintype I] :
    Module.Dual (Target k I) (I → Target k I) := rowAll (coord k)

def column (b : I → P k I) : I → Target k I := fun i => AddMonoidAlgebra.single 1 (b i)

omit [DecidableEq I] in
theorem D_eq (b : I → P k I) : D b = factorization (row k I) (column b) := rfl

theorem row_axis (i : I) : row k I (e (P k I) i) = coord k i := rowAll_basis _ _

def omitted (k : Type*) [Field k] (ι : J → I) (j : J) :
    Module.Dual (Target k I) (I → Target k I) := LinearMap.proj (ι j)

omit [Fintype I] [DecidableEq I] in
theorem omitted_column (ι : J → I) (h : ∀ j, b (ι j) = 0) (j : J) :
    omitted k ι j (column b) = 0 := by
  change AddMonoidAlgebra.single 1 (b (ι j)) = (0 : Target k I)
  rw [h,AddMonoidAlgebra.single_zero]

omit [DecidableEq I] in
theorem omitted_closed (ι : J → I) (h : ∀ j, b (ι j) = 0) (j : J) :
    delta (D b) (c (P k I) (ι j)) = 0 := by
  rw [D_eq,c,delta_contract]
  change scalar (omitted k ι j (column b)) = (0 : ordinary k I)
  rw [omitted_column ι h,scalar,map_zero]

omit [Fintype I] [DecidableEq I] in
theorem two [CharZero k] : IsUnit (2:Target k I) := by
  let f : k →+* Target k I := (algebraMap (P k I) (Target k I)).comp MvPowerSeries.C
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2:k) ≠ 0)).map f

#print axioms origin_exact
#print axioms origin_iff
#print axioms omitted_closed
end HigherReconstruction.Characteristic.K
