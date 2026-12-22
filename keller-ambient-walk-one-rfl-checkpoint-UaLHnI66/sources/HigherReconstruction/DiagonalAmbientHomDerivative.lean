import HigherReconstruction.DiagonalBRTVMatrixDG

/-! # Coefficient derivation on actual homogeneous Hom spaces
The inverse of the existing integral-degree matrix read reconstructs
the actual Laurent arrow. No statement about Hochschild classes or
about closure of a corrected cochain is made.
-/
noncomputable section

namespace HigherReconstruction.PointRecovery.Morita.Z2
open Characteristic.Upper DiagonalRight FormalDiagonalHessian
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
  {p : Periodic A} {U V W : Probe A p} {i j n : ℤ}

set_option maxHeartbeats 720000
set_option maxRecDepth 5000

private def entryDerivative (δ : Derivation k A A) (U V : Probe A p) (n : ℤ)
    (x : (shape U).entries (shape V) A n) : (shape U).entries (shape V) A n :=
  ⟨Matrix.of (fun a b => δ (x.val a b)), by
    intro a b h
    change δ (x.val a b) = 0
    rw [x.property a b h,map_zero]⟩

/-- Differentiate the base coefficient in every allowed matrix slot,
then reconstruct the same homogeneous degree, not just its parity. -/
def differentiate (δ : Derivation k A A) (x : Ar U V n) : Ar U V n :=
  (equiv U V n).symm (entryDerivative δ U V n (equiv U V n x))

theorem differentiate_matrix (δ : Derivation k A A) (x : Ar U V n) :
    matrix (differentiate δ x) = Matrix.of (fun a b => δ (matrix x a b)) :=
  congrArg Subtype.val
    ((equiv U V n).apply_symm_apply (entryDerivative δ U V n (equiv U V n x)))

private theorem matrix_add' (x y : Ar U V n) : matrix (x+y) = matrix x + matrix y :=
  congrArg Subtype.val ((read U V n).map_add x y)

private theorem matrix_smul' (c : A) (x : Ar U V n) :
    matrix (c • x) = c • matrix x :=
  congrArg Subtype.val ((read U V n).map_smul c x)

theorem differentiate_add (δ : Derivation k A A) (x y : Ar U V n) :
    differentiate δ (x+y) = differentiate δ x + differentiate δ y := by
  apply injective
  rw [differentiate_matrix,matrix_add',matrix_add',differentiate_matrix,differentiate_matrix]
  ext a b
  exact δ.map_add _ _

theorem differentiate_smul (δ : Derivation k A A) (c : A) (x : Ar U V n) :
    differentiate δ (c • x) = c • differentiate δ x + δ c • x := by
  apply injective
  rw [differentiate_matrix,matrix_smul',matrix_add',matrix_smul',matrix_smul',differentiate_matrix]
  ext a b
  simp only [Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Derivation.leibniz,mul_comm]

/-- The derivative is k-linear on the actual k-linear Hom complex
used by the ambient categorical table. It need not be a chain map. -/
def homDerivative (δ : Derivation k A A) (U V : Probe A p) (n : ℤ) :
    (DiagonalTensor.forget (algebraMap k A) (H U V)).X n →ₗ[k]
      (DiagonalTensor.forget (algebraMap k A) (H U V)).X n where
  toFun := differentiate δ
  map_add' := differentiate_add δ
  map_smul' c x := by
    let x₀ : Ar U V n := x
    change differentiate δ (algebraMap k A c • x₀) =
      algebraMap k A c • differentiate δ x₀
    rw [differentiate_smul,Derivation.map_algebraMap,zero_smul,add_zero]

/-- Actual composition of rectangular homogeneous arrows, no
identification of their source, middle, and target probes required. -/
theorem differentiate_comp (δ : Derivation k A A) (e : i+j=n)
    (x : Ar V W i) (y : Ar U V j) :
    differentiate δ (op e x y) =
      op e (differentiate δ x) y + op e x (differentiate δ y) := by
  apply injective
  rw [differentiate_matrix,mul,matrix_add',mul,mul,differentiate_matrix,differentiate_matrix]
  ext a b
  simp only [Matrix.of_apply,Matrix.add_apply,Matrix.mul_apply,map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  simp only [Derivation.leibniz,smul_eq_mul,mul_comm,add_comm]

#print axioms differentiate_matrix
#print axioms homDerivative
#print axioms differentiate_comp
end HigherReconstruction.PointRecovery.Morita.Z2
end
