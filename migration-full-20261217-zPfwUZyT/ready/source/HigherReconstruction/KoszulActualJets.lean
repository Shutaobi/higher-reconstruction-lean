import HigherReconstruction.KoszulActualScalar

/-! Project the actual full Laurent matrices to all finite coefficient
jets. The Laurent exponent and exterior entry labels are never changed. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
open DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open ContactFormal ContactFormal.Adic ContactFormal.Series
universe u v w
variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
variable {I : Type w} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 125000
set_option maxRecDepth 5000

abbrev EndJet (k : Type u) [Field k] (I : Type w) [Fintype I] (n : ℕ) :=
  E (Periodic (Disk.Layer k I n)) I

def cutEnd (n : ℕ) : ordinary k I →+* EndJet k I n :=
  changeRing I (AddMonoidAlgebra.mapRangeRingHom ℤ (cut (k:=k) (coordIdeal k I) n).toRingHom)

def extendEnd (n : ℕ) : EndJet k I n →+* EndJet K I n :=
  changeRing I (AddMonoidAlgebra.mapRangeRingHom ℤ (Disk.extend (algebraMap k K) I n))

def dropEnd {m n : ℕ} (h : m ≤ n) : EndJet k I n →+* EndJet k I m :=
  changeRing I (AddMonoidAlgebra.mapRangeRingHom ℤ (drop (k:=k) (coordIdeal k I) h).toRingHom)

omit [DecidableEq I] in
theorem cutEnd_coeff (n : ℕ) (x : ordinary k I) (i j : Leg I) (q : ℤ) :
    coeffs (cutEnd n x) i j q = cut (k:=k) (coordIdeal k I) n (coeffs x i j q) := by
  rw [cutEnd,change_coeffs,AddMonoidAlgebra.mapRangeRingHom_apply]
  rfl

theorem cutEnd_natural (n : ℕ) (x : ordinary k I) :
    extendEnd (K:=K) n (cutEnd n x) = cutEnd n (endom (algebraMap k K) I x) := by
  apply coeffs_ext
  intro i j
  apply AddMonoidAlgebra.ext
  intro q
  change coeffs (extendEnd (K:=K) n (cutEnd n x)) i j q = _
  rw [extendEnd,change_coeffs,AddMonoidAlgebra.mapRangeRingHom_apply,
    cutEnd_coeff,cutEnd_coeff,endom_apply]
  exact Disk.extend_cut _ _

omit [DecidableEq I] in
theorem dropEnd_cut {m n : ℕ} (h : m ≤ n) (x : ordinary k I) :
    dropEnd h (cutEnd n x) = cutEnd m x := by
  apply coeffs_ext
  intro i j
  apply AddMonoidAlgebra.ext
  intro q
  change coeffs (dropEnd h (cutEnd n x)) i j q = _
  rw [dropEnd,change_coeffs,AddMonoidAlgebra.mapRangeRingHom_apply,cutEnd_coeff,cutEnd_coeff]
  exact drop_cut _ _ _

theorem cutEnd_separated {x y : ordinary k I} (h : ∀ n, cutEnd n x = cutEnd n y) : x = y := by
  apply coeffs_ext
  intro i j
  apply AddMonoidAlgebra.ext
  intro q
  letI : IsAdicComplete (coordIdeal k I) (MvPowerSeries I k) := coordinate_adic_complete
  apply cut_separates (k:=k) (coordIdeal k I)
  intro n
  rw [← cutEnd_coeff,← cutEnd_coeff,h n]

omit [DecidableEq I] in
theorem cutEnd_diff (n : ℕ) (b : I → P k I) (x : ordinary k I) :
    cutEnd n (delta (D b) x) = delta (cutEnd n (D b)) (cutEnd n x) := by
  rw [delta_apply,map_sub,map_mul,map_mul,delta_apply,cutEnd]
  rw [← change_parity]

omit [DecidableEq I] in
theorem cutEnd_mul (n : ℕ) (x y : ordinary k I) :
    cutEnd n (x*y) = cutEnd n x * cutEnd n y := map_mul (cutEnd n) x y

abbrev jetWeight (p : ℤ) (n : ℕ) (x : EndJet k I n) :=
    wt p x

/-- Compatible End jets are taken in ONE homogeneous degree. In each
entry the single allowable Laurent exponent is fixed by row/column
weights already on the original object. -/
theorem cutEnd_limit (p : ℤ) (a : ∀ n, EndJet k I n)
    (grade : ∀ n, jetWeight p n (a n))
    (coh : ∀ m n (h : m ≤ n), dropEnd h (a n) = a m) :
    ∃ x : ordinary k I, wt p x ∧ ∀ n, cutEnd n x = a n := by
  classical
  let q₀ := fun (i j : Leg I) => (p+len I i-len I j)/2
  let z := fun (i j : Leg I) n => coeffs (a n) i j (q₀ i j)
  have hz (i j : Leg I) : Coherent (k:=k) (coordIdeal k I) (z i j) := by
    intro m n h
    have e := congrArg (fun x : EndJet k I m => coeffs x i j (q₀ i j)) (coh m n h)
    change coeffs (dropEnd h (a n)) i j (q₀ i j) = _ at e
    rw [dropEnd,change_coeffs,AddMonoidAlgebra.mapRangeRingHom_apply] at e
    exact e
  letI : IsAdicComplete (coordIdeal k I) (MvPowerSeries I k) := coordinate_adic_complete
  let y := fun i j => lift (coordIdeal k I) (z i j) (hz i j)
  let mat : Matrix (Leg I) (Leg I) (Target k I) :=
    fun i j => AddMonoidAlgebra.single (q₀ i j) (y i j)
  let F := (LinearMap.toMatrixAlgEquiv (exteriorPiBasis (Target k I) I)).symm mat
  have Fij (i j : Leg I) : coeffs F i j = mat i j := by
    rw [coeffs,← LinearMap.toMatrixAlgEquiv_apply]
    exact congrArg (fun (M : Matrix (Leg I) (Leg I) (Target k I)) => M i j)
      ((LinearMap.toMatrixAlgEquiv (exteriorPiBasis (Target k I) I)).apply_symm_apply mat)
  have hbad (i j : Leg I) (hp : 2 * q₀ i j ≠ p+len I i-len I j) : y i j = 0 := by
    apply cut_separates (k:=k) (coordIdeal k I)
    intro n
    rw [cut_lift,map_zero]
    exact grade n i j _ hp
  refine ⟨F,?_,?_⟩
  · intro i j
    change Mono (p+len I i-len I j) (coeffs F i j)
    rw [Fij]
    by_cases h : 2 * q₀ i j = p+len I i-len I j
    · exact Mono.single _ _ h
    · change Mono _ (AddMonoidAlgebra.single _ _)
      rw [hbad i j h,AddMonoidAlgebra.single_zero]
      exact Mono.zero _
  · intro n
    apply coeffs_ext
    intro i j
    apply AddMonoidAlgebra.ext
    intro q
    change coeffs (cutEnd n F) i j q = _
    rw [cutEnd_coeff,Fij]
    change cut (k:=k) (coordIdeal k I) n
      ((AddMonoidAlgebra.single (q₀ i j) (y i j)) q) = coeffs (a n) i j q
    have packed : coeffs (a n) i j =
        AddMonoidAlgebra.single (q₀ i j) (z i j n) := (grade n i j).pack
    by_cases h : q₀ i j = q
    · rw [packed,AddMonoidAlgebra.single_apply,AddMonoidAlgebra.single_apply,if_pos h,if_pos h,cut_lift]
    · rw [packed,AddMonoidAlgebra.single_apply,AddMonoidAlgebra.single_apply,if_neg h,if_neg h,map_zero]

#print axioms cutEnd_limit
#print axioms cutEnd_natural
#print axioms dropEnd_cut
#print axioms cutEnd_separated
#print axioms cutEnd_diff
end HigherReconstruction.ContactDescent.Small
