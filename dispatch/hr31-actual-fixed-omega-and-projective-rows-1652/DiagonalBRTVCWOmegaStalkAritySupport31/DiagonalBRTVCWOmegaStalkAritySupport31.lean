import HigherReconstruction.DiagonalBRTVCWBoundedSingularStage
import HigherReconstruction.DiagonalBRTVSYStalkStalkBounded

/-! Finite arity of the original full Ω-stage Hom with a bounded source
and stalk target. This concerns the full carrier, not a cutoff replacing
it. The same support calculation kills its actual arity zero at large t. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaAritySupport31

open scoped TensorProduct
open BoundedSingularStage (Carrier idx displaced_eq)
open StalkBounded (object)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

private theorem stage_from_zero31 {M : Coh R} (h : ∀ x : M.M, x = 0) :
    ∀ (p : ℕ) (x : stage k M p), x = 0
  | 0, x => h x
  | p+1, x => by
    refine TensorProduct.induction_on x rfl ?_ ?_
    · intro a z
      rw [stage_from_zero31 h p z, TensorProduct.tmul_zero]
    · intro a b ha hb
      rw [ha, hb, zero_add]

private theorem source_zero31 (A : BoundedCoh R) (T : Coh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (hi : i < A.lower ∨ A.upper < i) (a : Carrier k A (object T) t q) :
    a p i = 0 := by
  letI : Subsingleton (A.term i).M := A.outside i hi
  apply LinearMap.ext
  intro x
  change a p i x = 0
  rw [stage_from_zero31 k (fun z : (A.term i).M => Subsingleton.elim z 0) p x, map_zero]

private theorem target_zero31 (A : BoundedCoh R) (T : Coh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (hi : idx q p t i ≠ 0) (a : Carrier k A (object T) t q) :
    a p i = 0 := by
  letI : Subsingleton ((object T).term (idx q p t i)).M :=
    StalkComplex.nonzero_degree_trivial T (idx q p t i) hi
  apply LinearMap.ext
  intro x
  change a p i x = 0
  exact stage_from_zero31 k
    (fun z : ((object T).term (idx q p t i)).M => Subsingleton.elim z 0) t (a p i x)

def arityCeil31 (A : BoundedCoh R) (q : ℤ) (t : ℕ) : ℕ :=
  (A.upper + q + (t : ℤ)).toNat

theorem omegaStalk_above_arity31 (A : BoundedCoh R) (T : Coh R) (q : ℤ) (p t : ℕ)
    (hp : arityCeil31 A q t < p) (a : Carrier k A (object T) t q) (i : ℤ) :
    a p i = 0 := by
  by_cases hi : idx q p t i = 0
  · have hs : A.upper < i := by
      simp only [idx, BoundedCoh.target_eq, displaced_eq] at hi
      unfold arityCeil31 at hp
      omega
    exact source_zero31 k A T q p t i (Or.inr hs) a
  · exact target_zero31 k A T q p t i hi a

theorem omegaStalk_arity_zero_vanish31 (A : BoundedCoh R) (T : Coh R) (q : ℤ) (t : ℕ)
    (h : -(t : ℤ) - q < A.lower) (a : Carrier k A (object T) t q) (i : ℤ) :
    a 0 i = 0 := by
  by_cases hi : idx q 0 t i = 0
  · have hs : i < A.lower := by
      simp only [idx, BoundedCoh.target_eq, displaced_eq, Nat.cast_zero, sub_zero] at hi
      omega
    exact source_zero31 k A T q 0 t i (Or.inl hs) a
  · exact target_zero31 k A T q 0 t i hi a

#print axioms omegaStalk_above_arity31
#print axioms omegaStalk_arity_zero_vanish31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaAritySupport31
end
