import HigherReconstruction.DiagonalProbe

/-!
# Recursive exterior monomials and the vacuum slot

The basis index is a recursively nested sum. This module pins its two
halves to the actual generators rather than guessing an order from the
cardinality. It will let us single out the period-ratio axis even when
the chosen `Fintype.equivFin` does not put it first.
-/

namespace HigherReconstruction.DiagonalExterior
noncomputable section
open FormalDiagonalHessian CompletedDiagonalOperators ExteriorCoordinates ExteriorFiniteBasis
open DiagonalWeights ExteriorSplit

variable (R : Type*) [CommRing R]

def vacuum : (n : ℕ) → Idx n
  | 0 => PUnit.unit
  | n+1 => Sum.inl (vacuum n)

def summit : (n : ℕ) → Idx n
  | 0 => PUnit.unit
  | n+1 => Sum.inr (summit n)

theorem vacuum_weight (n : ℕ) : weight n (vacuum n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem summit_weight (n : ℕ) : weight n (summit n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change weight n (summit n)+1 = _
    rw [ih,Int.natCast_succ]

def insertFin (n : ℕ) : (Fin n → R) →ₗ[R] (Fin (n+1) → R) :=
  (finSplit R n).symm.toLinearMap.comp (LinearMap.inl R (Fin n → R) R)

def axisFin (n : ℕ) : Fin (n+1) → R := (finSplit R n).symm axis

theorem expand_zero (i : Idx 0) : exteriorFinBasis R 0 i = 1 := by
  erw [exteriorFinBasis,Module.Basis.map_apply,Module.Basis.singleton_apply]
  exact map_one (exteriorZero R (Fin 0 → R)).symm

theorem map_insertFin (n : ℕ) (x : Ext R (Fin n → R)) :
    ExteriorAlgebra.map (insertFin R n) x = (exteriorCongr (finSplit R n)).symm (embed x) := by
  rw [insertFin,← ExteriorAlgebra.map_comp_map]
  rfl

theorem expand_old (n : ℕ) (i : Idx n) :
    exteriorFinBasis R (n+1) (Sum.inl i) =
      ExteriorAlgebra.map (insertFin R n) (exteriorFinBasis R n i) := by
  erw [exteriorFinBasis,Module.Basis.map_apply,Module.Basis.prod_apply,map_insertFin]
  change (exteriorCongr (finSplit R n)).symm
    (assemble (exteriorFinBasis R n i,0)) = _
  rw [assemble_apply,map_zero,mul_zero,add_zero]

theorem expand_new (n : ℕ) (i : Idx n) :
    exteriorFinBasis R (n+1) (Sum.inr i) =
      ExteriorAlgebra.ι R (axisFin R n) *
      ExteriorAlgebra.map (insertFin R n) (exteriorFinBasis R n i) := by
  erw [exteriorFinBasis,Module.Basis.map_apply,Module.Basis.prod_apply,map_insertFin]
  change (exteriorCongr (finSplit R n)).symm
    (assemble (0,exteriorFinBasis R n i)) = _
  rw [assemble_apply,map_zero,zero_add,map_mul,eps]
  exact congrArg (fun z => z * _) (ExteriorAlgebra.map_apply_ι (finSplit R n).symm.toLinearMap axis)

theorem vacuum_fin (n : ℕ) : exteriorFinBasis R n (vacuum n) = 1 := by
  induction n with
  | zero => exact expand_zero R _
  | succ n ih => rw [vacuum,expand_old,ih,map_one]

theorem vacuum_pi (I : Type*) [Fintype I] :
    exteriorPiBasis R I (vacuum (Fintype.card I)) = 1 := by
  rw [exteriorPiBasis,Module.Basis.map_apply,vacuum_fin]
  exact map_one (exteriorCongr (piCongr R (Fintype.equivFin I).symm))

variable {A I : Type*} [CommRing A] [Fintype I]

abbrev extVec (A I : Type*) [CommRing A] [Fintype I] :=
  vectors (exteriorPiBasis (Periodic A) I) (weight (Fintype.card I))

theorem one_mem : (1 : Ext (Periodic A) (I → Periodic A)) ∈ extVec A I 0 := by
  have h := basis_mem (exteriorPiBasis (Periodic A) I)
    (weight (Fintype.card I)) (vacuum (Fintype.card I))
  rwa [vacuum_pi,vacuum_weight,neg_zero] at h

#print axioms expand_old
#print axioms expand_new
#print axioms one_mem
end
end HigherReconstruction.DiagonalExterior
