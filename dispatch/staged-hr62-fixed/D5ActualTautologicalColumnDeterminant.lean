import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.Basic

/-! A specified square matrix of path coordinates, not an unrelated
matrix, gives a column basis precisely when its determinant is a unit.
A residue-field basis detects the actual determinant, whose principal
localization then reads those same columns. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine

theorem actualUnitMatrix_columns_basis
    {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (C : Matrix I I R) (hdet : IsUnit C.det) :
    ∃ b : Module.Basis I R (I → R), ∀ i j, b j i = C i j := by
  let A : Matrix I I R ≃ₐ[R] Module.End R (I → R) := Matrix.toLinAlgEquiv'
  have hu : IsUnit (A C) := ((Matrix.isUnit_iff_isUnit_det C).mpr hdet).map A.toAlgHom
  let e : (I → R) ≃ₗ[R] (I → R) := LinearEquiv.ofBijective (A C) ((Module.End.isUnit_iff _).mp hu)
  refine ⟨(Pi.basisFun R I).map e, ?_⟩
  intro i j
  rw [Module.Basis.map_apply]
  change Matrix.toLinAlgEquiv' C (Pi.basisFun R I j) i = C i j
  rw [Matrix.toLinAlgEquiv'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one, Matrix.col_apply]

theorem actualMatrix_columns_unit_of_basis
    {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (C : Matrix I I R) (b : Module.Basis I R (I → R))
    (read : ∀ i j, b j i = C i j) : IsUnit C.det := by
  let A : Matrix I I R ≃ₐ[R] Module.End R (I → R) := Matrix.toLinAlgEquiv'
  let e : (I → R) ≃ₗ[R] (I → R) := b.equivFun.symm
  have same : A C = e.toLinearMap := by
    apply (Pi.basisFun R I).ext
    intro j
    funext i
    have oneColumn : b.equivFun.symm (Pi.single j (1 : R)) = b j := by
      simpa only [Module.Basis.ofEquivFun_equivFun] using
        (congrFun (Module.Basis.coe_ofEquivFun b.equivFun) j).symm
    change Matrix.toLinAlgEquiv' C (Pi.basisFun R I j) i = b.equivFun.symm (Pi.basisFun R I j) i
    rw [Matrix.toLinAlgEquiv'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one, Matrix.col_apply, oneColumn]
    exact (read i j).symm
  have hu : IsUnit (A C) := by
    rw [same]
    exact (Module.End.isUnit_iff _).mpr e.bijective
  have hv := hu.map A.symm.toAlgHom
  change IsUnit (A.symm (A C)) at hv
  rw [A.symm_apply_apply] at hv
  exact (Matrix.isUnit_iff_isUnit_det C).mp hv

theorem actualMatrix_residue_basis_det_nonzero
    {R K I : Type*} [CommRing R] [Field K] [Fintype I] [DecidableEq I]
    (q : R →+* K) (C : Matrix I I R) (b : Module.Basis I K (I → K))
    (read : ∀ i j, b j i = q (C i j)) : q C.det ≠ 0 := by
  have hu : IsUnit (q.mapMatrix C).det := actualMatrix_columns_unit_of_basis (q.mapMatrix C) b read
  rw [← RingHom.map_det] at hu
  exact hu.ne_zero

theorem actualMatrix_columns_basis_away_det
    {R D I : Type*} [CommRing R] [CommRing D] [Algebra R D] [Fintype I] [DecidableEq I]
    (C : Matrix I I R) [IsLocalization.Away C.det D] :
    ∃ b : Module.Basis I D (I → D), ∀ i j, b j i = algebraMap R D (C i j) := by
  have hu : IsUnit (algebraMap R D C.det) :=
    IsLocalization.map_units D (⟨C.det, Submonoid.mem_powers C.det⟩ : Submonoid.powers C.det)
  rw [RingHom.map_det] at hu
  exact actualUnitMatrix_columns_basis ((algebraMap R D).mapMatrix C) hu

#print axioms actualUnitMatrix_columns_basis
#print axioms actualMatrix_columns_unit_of_basis
#print axioms actualMatrix_residue_basis_det_nonzero
#print axioms actualMatrix_columns_basis_away_det
end HigherReconstruction.D5ActualAffine
end
