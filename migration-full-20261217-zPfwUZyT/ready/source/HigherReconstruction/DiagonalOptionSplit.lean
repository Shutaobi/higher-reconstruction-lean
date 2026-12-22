import HigherReconstruction.DiagonalExteriorMonomials

/-!
# Split the period axis of the actual exterior algebra

No assumption is made about the ordering of indices chosen by
`Fintype.equivFin`. The maps are exterior extension/projection, and the
second row is projection after contraction with the distinguished dual.
-/

namespace HigherReconstruction.DiagonalExterior
noncomputable section
open FormalDiagonalHessian CompletedDiagonalOperators ExteriorCoordinates ExteriorFiniteBasis
open DiagonalWeights ExteriorSplit DiagonalMixed

variable (R I : Type*) [CommRing R]

def split : (Option I → R) ≃ₗ[R] (I → R) × R where
  toFun x := (fun i => x (some i), x none)
  invFun v i := Option.elim i v.2 v.1
  left_inv _ := by funext i; cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev Big := Ext R (Option I → R)
abbrev Small := Ext R (I → R)
def together : Big R I ≃ₗ[R] Small R I × Small R I :=
  (exteriorCongr (split R I)).toLinearEquiv.trans ExteriorSplit.equiv

def includeMap : (I → R) →ₗ[R] (Option I → R) :=
  (split R I).symm.toLinearMap.comp (LinearMap.inl R _ _)

def deleteMap : (Option I → R) →ₗ[R] (I → R) :=
  (LinearMap.fst R _ _).comp (split R I).toLinearMap

def front : Option I → R := (split R I).symm axis

theorem old_row (x : Big R I) :
    (together R I x).1 = ExteriorAlgebra.map (deleteMap R I) x := by
  rw [deleteMap,← ExteriorAlgebra.map_comp_map]
  rfl

theorem new_row (x : Big R I) :
    (together R I x).2 =
      ExteriorAlgebra.map (deleteMap R I) (contract (LinearMap.proj none) x) := by
  have h : (LinearMap.proj none : Module.Dual R (Option I → R)).comp
      (split R I).symm.toLinearMap = axisDual := rfl
  rw [← old_row]
  change project (contract axisDual (exteriorCongr (split R I) x)) =
    project (exteriorCongr (split R I) (contract (LinearMap.proj none) x))
  rw [← exteriorCongr_contract,h]

theorem join (x y : Small R I) :
    (together R I).symm (x,y) = ExteriorAlgebra.map (includeMap R I) x +
      wedge (front R I) (ExteriorAlgebra.map (includeMap R I) y) := by
  change (exteriorCongr (split R I)).symm (assemble (x,y)) = _
  rw [assemble_apply,map_add,map_mul,includeMap,← ExteriorAlgebra.map_comp_map,wedge_apply]
  exact congrArg (fun v => _ + v * _) (ExteriorAlgebra.map_apply_ι (split R I).symm.toLinearMap axis)

theorem contract_rows (x : Big R I) :
    together R I (contract (LinearMap.proj none) x) = ((together R I x).2,0) := by
  apply Prod.ext
  · exact (old_row R I _).trans (new_row R I x).symm
  · rw [new_row]
    change ExteriorAlgebra.map _ (contract _ (contract _ x)) = 0
    rw [← Module.End.mul_apply,contract_sq,LinearMap.zero_apply,map_zero]

#print axioms old_row
#print axioms new_row
#print axioms join
#print axioms contract_rows
end
end HigherReconstruction.DiagonalExterior
