import HigherReconstruction.MoserFormalJetPoint

/-! Form the polynomial multiplication equations of the actual truncated
free algebra with its word multiplication. -/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

open Matrix Finset Finset.Nat
open HigherReconstruction.Moser.FormalFlow
open scoped Matrix PowerSeries

variable {k X j : Type*} [Field k] {n : ℕ}

def jProductLinRight (P : JetVec k X n) : JetVec k X n →ₗ[k] JetVec k X n where
  toFun := jProduct P
  map_add' Q R := by
    apply Subtype.ext
    funext u
    change times (pad P.val) (pad (Q+R).val) u.val =
      times (pad P.val) (pad Q.val) u.val + times (pad P.val) (pad R.val) u.val
    unfold times
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    by_cases h : l.2 < n <;> simp [pad, h]
  map_smul' a Q := by
    apply Subtype.ext
    funext u
    change times (pad P.val) (pad (a • Q).val) u.val =
      a • times (pad P.val) (pad Q.val) u.val
    unfold times
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    by_cases h : l.2 < n <;> simp [pad, h]

def jProductLin : JetVec k X n →ₗ[k] JetVec k X n →ₗ[k] JetVec k X n where
  toFun := jProductLinRight
  map_add' P Q := by
    apply LinearMap.ext
    intro R
    apply Subtype.ext
    funext u
    change times (pad (P+Q).val) (pad R.val) u.val =
      times (pad P.val) (pad R.val) u.val + times (pad Q.val) (pad R.val) u.val
    unfold times
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    by_cases h : l.1 < n <;> simp [pad, h, LinearMap.add_apply]
  map_smul' a P := by
    apply LinearMap.ext
    intro R
    apply Subtype.ext
    funext u
    change times (pad (a • P).val) (pad R.val) u.val =
      a • times (pad P.val) (pad R.val) u.val
    unfold times
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    by_cases h : l.1 < n <;> simp [pad, h, LinearMap.smul_apply]

theorem actual_mul_matrix_eq [CharZero k] [Fintype j] [DecidableEq j]
    (b : Module.Basis j k (JetVec k X n)) (D : ℕ → AugJetDerivation k X n) (p q : j) :
    let G := matSeries b (backward (fun s => (D s).toLin))
    G *ᵥ (fun a => PowerSeries.C (b.repr (jProduct (b p) (b q)) a)) =
      scalarProduct b jProductLin (fun a => G a p) (fun a => G a q) := by
  dsimp only
  rw [← vecSeries_constant]
  exact backward_scalarProduct b jProductLin _ (fun s => (D s).leibniz) p q

#print axioms actual_mul_matrix_eq
end HigherReconstruction.Moser.InverseLimit
