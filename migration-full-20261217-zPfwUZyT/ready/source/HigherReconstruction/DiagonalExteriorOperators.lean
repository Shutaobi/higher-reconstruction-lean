import HigherReconstruction.DiagonalExteriorChange
import HigherReconstruction.DiagonalScalarMatrix

/-!
# The change-of-rings matrix is the actual extension of the exterior operators

In particular, contractions descend by the same exterior differential,
rather than a priori by conjugation with an unspecified matrix.
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open CompletedDiagonalOperators ExteriorCoordinates ExteriorFiniteBasis DiagonalExterior
open scoped Classical
variable {R T I J : Type*} [CommRing R] [CommRing T] (φ : R →+* T)
open DiagonalMixed
variable [Fintype I]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 110000 in
theorem ext_coord (x : Λ R I) (i : Leg I) :
    (exteriorPiBasis T I).repr (extChange φ I x) i =
      φ ((exteriorPiBasis R I).repr x i) := by
  conv_lhs => rw [← (exteriorPiBasis R I).sum_repr x]
  rw [map_sum,map_sum,Finsupp.finset_sum_apply,Finset.sum_eq_single i]
  · rw [ext_smul,ext_basis,map_smul,Finsupp.smul_apply,Module.Basis.repr_self,
      Finsupp.single_eq_same,smul_eq_mul,mul_one]
  · intro j _ h
    rw [ext_smul,ext_basis,map_smul,Finsupp.smul_apply,Module.Basis.repr_self,
      Finsupp.single_eq_of_ne (Ne.symm h),smul_zero]
  · simp

theorem change_on_basis (f : E R I) (j : Leg I) :
    changeRing I φ f (exteriorPiBasis T I j) = extChange φ I (f (exteriorPiBasis R I j)) := by
  apply (exteriorPiBasis T I).repr.injective
  ext i : 1
  rw [ext_coord]
  exact change_coeffs φ f i j

theorem change_wedge (v : I → R) :
    changeRing I φ (wedge (R := R) v) = wedge (R := T) (fun i => φ (v i)) := by
  apply (exteriorPiBasis T I).ext
  intro j
  rw [change_on_basis,wedge_apply,map_mul,ext_generators,ext_basis,wedge_apply]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 110000 in
theorem ext_contract (x : Λ R I) (a : I → R) :
    extChange φ I (contract (rowAll a) x) =
      contract (rowAll (fun i => φ (a i))) (extChange φ I x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [ext_scalar,contract,CliffordAlgebra.contractLeft_algebraMap,
      CliffordAlgebra.contractLeft_algebraMap,map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | ι_mul x v hx =>
    have h (z : Λ R I) : extChange φ I (CliffordAlgebra.ι 0 v * z) =
        CliffordAlgebra.ι 0 (fun i => φ (v i)) * extChange φ I z := by
      rw [map_mul]
      exact congrArg (fun t => t * _) (ext_generators φ v)
    rw [h,contract,CliffordAlgebra.contractLeft_ι_mul,map_sub,ext_smul,h,hx,
      CliffordAlgebra.contractLeft_ι_mul,rowAll_apply,rowAll_apply,map_sum]
    simp only [map_mul]

theorem change_contract (a : I → R) :
    changeRing I φ (contract (rowAll a)) = contract (rowAll (fun i => φ (a i))) := by
  apply (exteriorPiBasis T I).ext
  intro j
  rw [change_on_basis,ext_contract,ext_basis]

theorem change_factorization (a b : I → R) :
    changeRing I φ (factorization (rowAll a) b) =
      factorization (rowAll (fun i => φ (a i))) (fun i => φ (b i)) := by
  rw [factorization,map_add,change_contract,change_wedge]
  rfl

#print axioms change_on_basis
#print axioms change_contract
#print axioms change_factorization
end
end HigherReconstruction.DiagonalOrdinary
