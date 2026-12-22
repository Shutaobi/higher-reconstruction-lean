import HigherReconstruction.DiagonalExteriorWord

/-!
# Top and vacuum coordinates in the actual exterior algebra

Left multiplication by the ordered top word is exactly the rank-one
operator x ↦ aug(x)·ω. This will identify the corner selected in Y.
-/

namespace HigherReconstruction.DiagonalExterior
noncomputable section
open CompletedDiagonalOperators ExteriorCoordinates ExteriorFiniteBasis KoszulExteriorCone
variable {R I J : Type*} [CommRing R]
open DiagonalWeights

theorem aug_map {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (L : M →ₗ[R] N) (x : Ext R M) :
    aug (ExteriorAlgebra.map L x) = aug x := by
  have he : (aug (R := R) (V := N)).comp (ExteriorAlgebra.map L) = aug := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    change aug (ExteriorAlgebra.map L (ExteriorAlgebra.ι R v)) = aug (ExteriorAlgebra.ι R v)
    rw [ExteriorAlgebra.map_apply_ι, aug_ι, aug_ι]
  exact AlgHom.congr_fun he x

theorem aug_fin (n : ℕ) (i : Idx n) (h : i ≠ vacuum n) :
    aug (exteriorFinBasis R n i) = 0 := by
  induction n with
  | zero => exact (h (Subsingleton.elim (α := PUnit) _ _)).elim
  | succ n ih =>
    rcases i with i|i
    · rw [expand_old,aug_map]
      exact ih i (fun hi => h (congrArg Sum.inl hi))
    · rw [expand_new,map_mul,aug_ι,zero_mul]

theorem aug_coord [Fintype I] (x : Ext R (I → R)) :
    (exteriorPiBasis R I).repr x (vacuum (Fintype.card I)) = aug x := by
  classical
  have he : (exteriorPiBasis R I).coord (vacuum (Fintype.card I)) =
      (aug (R := R) (V := I → R)).toLinearMap := by
    apply (exteriorPiBasis R I).ext
    intro j
    rw [Module.Basis.coord_apply,Module.Basis.repr_self,AlgHom.toLinearMap_apply]
    by_cases hj : j = vacuum (Fintype.card I)
    · rw [hj,Finsupp.single_eq_same,vacuum_pi,map_one]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hj),exteriorPiBasis,Module.Basis.map_apply]
      exact ((aug_map (piCongr R (Fintype.equivFin I).symm).toLinearMap _).trans (aug_fin _ j hj)).symm
  exact DFunLike.congr_fun he x

variable [DecidableEq I]

theorem word_swap (s : List I) (v : I → R) :
    word R s * ExteriorAlgebra.ι R v =
      twist s.length (ExteriorAlgebra.ι R v * word R s) := by
  induction s with
  | nil => rw [word,one_mul,mul_one]; rfl
  | cons i s ih =>
    let a := ExteriorAlgebra.ι R (Pi.single i 1 : I → R)
    let b := ExteriorAlgebra.ι R v
    have ha : a * b = -(b*a) := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    rw [word,List.length_cons,Int.natCast_succ,twist_succ,mul_assoc,ih]
    change LinearMap.mulLeft R a (twist s.length (b*word R s)) = _
    rw [twist_map,LinearMap.mulLeft_apply,← mul_assoc,ha,neg_mul,mul_assoc]
    unfold twist
    split <;> rfl

theorem word_kills (s : List I) (i : I) (hi : i ∈ s) :
    ExteriorAlgebra.ι R (Pi.single i 1) * word R s = 0 := by
  induction s with
  | nil => contradiction
  | cons j s ih =>
    rw [word,← mul_assoc]
    rcases List.mem_cons.mp hi with rfl|ht
    · rw [ExteriorAlgebra.ι_sq_zero,zero_mul]
    · rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _),
        neg_mul,mul_assoc,ih ht,mul_zero,neg_zero]

variable [Fintype I]

omit [DecidableEq I] in
theorem omega_left (v : I → R) : ExteriorAlgebra.ι R v * omegaForm R I = 0 := by
  classical
  rw [← (Pi.basisFun R I).sum_repr v,map_sum,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,smul_mul_assoc,Pi.basisFun_apply,← full_word,word_kills _ _ (enumeration_all i),smul_zero]

omit [DecidableEq I] in
theorem omega_right (v : I → R) : omegaForm R I * ExteriorAlgebra.ι R v = 0 := by
  classical
  rw [← full_word,word_swap,full_word,omega_left]
  unfold twist
  split <;> simp

omit [DecidableEq I] in
theorem omega_apply (x : Ext R (I → R)) : omegaForm R I * x = aug x • omegaForm R I := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes,← Algebra.commutes,Algebra.smul_def]
    rfl
  | add x y hx hy => rw [mul_add,hx,hy,map_add,add_smul]
  | ι_mul x v _ =>
    change omegaForm R I * (ExteriorAlgebra.ι R v * x) =
      aug (ExteriorAlgebra.ι R v * x) • omegaForm R I
    rw [← mul_assoc,omega_right,zero_mul,map_mul,aug_ι,zero_mul,zero_smul]

#print axioms aug_coord
#print axioms omega_left
#print axioms omega_apply
end
end HigherReconstruction.DiagonalExterior
