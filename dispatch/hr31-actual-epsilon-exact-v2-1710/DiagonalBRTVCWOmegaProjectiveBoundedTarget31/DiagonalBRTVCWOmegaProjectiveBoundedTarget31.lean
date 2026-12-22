import HigherReconstruction.DiagonalBRTVCWOmegaProjectiveLargeVanish31

/-! The actual noncommutative-form stage has finite arity in each degree
for any two bounded endpoints. At large t its arity-zero row vanishes
under the genuine support bound, independently of any stalk argument. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaArityStrip31

open scoped TensorProduct
open BoundedSingularStage (Carrier idx displaced_eq)
open BoundedSingularStageComplex (stageComplex stageDifferential)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

private theorem tensor_from_vanishing31 {M : Coh R} (h : ∀ x : M.M, x = 0) :
    ∀ (p : ℕ) (x : stage k M p), x = 0
  | 0, x => h x
  | p+1, x => by
    refine TensorProduct.induction_on x rfl ?_ ?_
    · intro a z
      rw [tensor_from_vanishing31 h p z, TensorProduct.tmul_zero]
    · intro a b ha hb
      rw [ha, hb, zero_add]

private theorem bounded_source_vanish31 (A B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (hi : i < A.lower ∨ A.upper < i) (a : Carrier k A B t q) : a p i = 0 := by
  letI : Subsingleton (A.term i).M := A.outside i hi
  apply LinearMap.ext
  intro x
  change a p i x = 0
  rw [tensor_from_vanishing31 k (fun z : (A.term i).M => Subsingleton.elim z 0) p x, map_zero]

private theorem bounded_target_vanish31 (A B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (hi : idx q p t i < B.lower ∨ B.upper < idx q p t i)
    (a : Carrier k A B t q) : a p i = 0 := by
  letI : Subsingleton (B.term (idx q p t i)).M := B.outside (idx q p t i) hi
  apply LinearMap.ext
  intro x
  change a p i x = 0
  exact tensor_from_vanishing31 k
    (fun z : (B.term (idx q p t i)).M => Subsingleton.elim z 0) t (a p i x)

def omegaBoundedArityCeil31 (A B : BoundedCoh R) (q : ℤ) (t : ℕ) : ℕ :=
  (A.upper + q + (t : ℤ) - B.lower).toNat

theorem omegaBounded_above_arity31 (A B : BoundedCoh R) (q : ℤ) (p t : ℕ)
    (hp : omegaBoundedArityCeil31 A B q t < p) (a : Carrier k A B t q) (i : ℤ) :
    a p i = 0 := by
  by_cases h : A.upper < i
  · exact bounded_source_vanish31 k A B q p t i (Or.inr h) a
  · have hi : idx q p t i < B.lower := by
      simp only [idx, BoundedCoh.target_eq, displaced_eq]
      unfold omegaBoundedArityCeil31 at hp
      omega
    exact bounded_target_vanish31 k A B q p t i (Or.inl hi) a

theorem omegaBounded_arity_zero_vanish31 (A B : BoundedCoh R) (q : ℤ) (t : ℕ)
    (h : B.upper < A.lower + q + (t : ℤ)) (a : Carrier k A B t q) (i : ℤ) :
    a 0 i = 0 := by
  by_cases hi : i < A.lower
  · exact bounded_source_vanish31 k A B q 0 t i (Or.inl hi) a
  · have ht : B.upper < idx q 0 t i := by
      simp only [idx, BoundedCoh.target_eq, displaced_eq, Nat.cast_zero, sub_zero]
      omega
    exact bounded_target_vanish31 k A B q 0 t i (Or.inr ht) a

theorem bounded_projective_omega_large_boundary31 (A B : BoundedCoh R) (q : ℤ) (t : ℕ)
    (hP : ∀ i : ℤ, Module.Projective R (A.term i).M)
    (h : B.upper < A.lower + (q+1) + (t : ℤ))
    (a : Carrier k A B t (q+1)) (ha : (stageComplex k A B t).d (q+1) a = 0) :
    ∃ y : Carrier k A B t q, (stageComplex k A B t).d q y = a := by
  have hs : aboveZero31 k a (omegaBoundedArityCeil31 A B (q+1) t) :=
    fun p hp i => omegaBounded_above_arity31 k A B (q+1) p t hp a i
  obtain ⟨y,hy⟩ := strip_to_arity_zero31 k q t hP (omegaBoundedArityCeil31 A B (q+1) t) a ha hs
  have hz : a - stageDifferential k (A:=A) (B:=B) q t y = 0 := by
    funext p i
    cases p with
    | zero =>
      exact omegaBounded_arity_zero_vanish31 k A B (q+1) t h
        (a - stageDifferential k (A:=A) (B:=B) q t y) i
    | succ p => exact hy (p+1) (Nat.zero_lt_succ p) i
  exact ⟨y,(sub_eq_zero.mp hz).symm⟩

#print axioms omegaBounded_above_arity31
#print axioms omegaBounded_arity_zero_vanish31
#print axioms bounded_projective_omega_large_boundary31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaArityStrip31
end
