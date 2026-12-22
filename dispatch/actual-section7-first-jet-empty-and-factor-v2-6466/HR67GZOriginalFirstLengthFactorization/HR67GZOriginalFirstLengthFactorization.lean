import HigherReconstruction.HR67GZOriginalFirstSuffix
import HigherReconstruction.HR67GZZeroOrdinaryCoordinates
import HigherReconstruction.GZJetQuotientBase

/-! Exact positive-length and squared-positive-length tests in the
original degree-zero complete convolution algebra. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped BigOperators Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

def originalNativeZeroAugment : ZeroArray k q →ₗ[k] (I → k) :=
  LinearMap.pi fun i => LinearMap.proj ⟨⟨i,[],trivial⟩,rfl⟩

theorem originalNativeZeroAugment_proj_zero {x : q.Path → k}
    (hx : OriginalLengthFloor 1 x) :
    originalNativeZeroAugment (degreeProjection 0 x) = 0 := by
  funext i
  exact hx ⟨i,[],trivial⟩ (by change (0 : ℕ) < 1; exact Nat.zero_lt_succ 0)

theorem originalNativeZeroAugment_floor {x : ZeroArray k q}
    (hx : originalNativeZeroAugment x = 0) : OriginalLengthFloor 1 (extendLinear 0 x) := by
  intro p hp
  have hz : p.arrows.length = 0 := by omega
  have hw : p.arrows = [] := List.length_eq_zero_iff.mp hz
  have h : p = (⟨p.start,[],trivial⟩ : q.Path) := by
    cases p with
    | mk v w e =>
      change w = [] at hw
      cases hw
      rfl
  rw [h]
  change (if e : degree I J q (⟨p.start,[],trivial⟩ : q.Path) = 0 then
    x ⟨⟨p.start,[],trivial⟩,e⟩ else 0) = 0
  rw [dif_pos (show degree I J q (⟨p.start,[],trivial⟩ : q.Path) = 0 from rfl)]
  exact congrFun hx p.start

theorem originalNativeFirstLengthCut_zero_iff (x : ZeroArray k q) :
    JetQuotient.cut pathLength 1 x = 0 ↔ OriginalLengthFloor 2 (extendLinear 0 x) := by
  constructor
  · intro hx p hp
    by_cases h : degree I J q p = 0
    · change (if e : degree I J q p = 0 then x ⟨p,e⟩ else 0) = 0
      rw [dif_pos h]
      exact congrFun hx (⟨⟨p,h⟩,Nat.le_of_lt_succ hp⟩ : JetQuotient.Short pathLength 1)
    · exact extend_homogeneous 0 x p h
  · intro hx
    funext p
    change x p.val = 0
    exact (congrFun (project_extend 0 x) p.val).symm.trans
      (hx p.val.val (Nat.lt_succ_of_le p.property))

theorem originalNativeZeroMul_firstLength_zero {x y : ZeroArray k q}
    (n m : ℕ) (hnm : 2 ≤ n + m)
    (hx : OriginalLengthFloor n (extendLinear 0 x)) (hy : OriginalLengthFloor m (extendLinear 0 y)) :
    JetQuotient.cut pathLength 1 (zeroMul x y) = 0 := by
  apply (originalNativeFirstLengthCut_zero_iff (zeroMul x y)).mpr
  rw [extend_mul]
  exact fun p hp => originalLengthFloor_prod hx hy p (lt_of_lt_of_le hp hnm)

private theorem originalDegreeProjection_mul (x y : q.Path → k) :
    degreeProjection 0 (prod x y) = zeroMul (degreeProjection 0 x) (degreeProjection 0 y) := by
  have h := congrArg (ordinaryZeroCoefficients (k:=k) (q:=q)) (restrict_mul x y)
  rw [ordinaryZeroCoefficients_restrict,ordinaryZeroCoefficients_mul,
    ordinaryZeroCoefficients_restrict,ordinaryZeroCoefficients_restrict] at h
  exact h

theorem originalNativeFirstLengthCut_factorization [Fintype J] (x : ZeroArray k q)
    (hx : JetQuotient.cut pathLength 1 x = 0) :
    ∃ f g : J → ZeroArray k q, (∀ a, originalNativeZeroAugment (f a) = 0) ∧
      (∀ a, originalNativeZeroAugment (g a) = 0) ∧ x = ∑ a : J, zeroMul (f a) (g a) := by
  let y := extendLinear 0 x
  have hy : OriginalLengthFloor 2 y := (originalNativeFirstLengthCut_zero_iff x).mp hx
  have hy₁ : OriginalLengthFloor 1 y := fun p hp => hy p (by omega)
  let f : J → ZeroArray k q := fun a => degreeProjection 0 (atom (q.src a) [a])
  let g : J → ZeroArray k q := fun a => degreeProjection 0 (originalFirstSuffix y a)
  refine ⟨f,g,?_,?_,?_⟩
  · intro a
    exact originalNativeZeroAugment_proj_zero
      (originalLengthFloor_atom (k:=k) (q:=q) (q.src a) [a])
  · intro a
    exact originalNativeZeroAugment_proj_zero (originalFirstSuffix_floor y hy a)
  · calc
      x = degreeProjection 0 y := (project_extend 0 x).symm
      _ = degreeProjection 0 (∑ a : J, prod (atom (q.src a) [a]) (originalFirstSuffix y a)) :=
        congrArg (degreeProjection 0) (originalFirstSuffix_factorization y hy₁)
      _ = ∑ a : J, zeroMul (f a) (g a) := by
        rw [map_sum]
        exact Finset.sum_congr rfl (fun a _ => originalDegreeProjection_mul _ _)

#print axioms originalNativeZeroAugment_floor
#print axioms originalNativeFirstLengthCut_zero_iff
#print axioms originalNativeZeroMul_firstLength_zero
#print axioms originalNativeFirstLengthCut_factorization
end HigherReconstruction.PCDual.GZ.Literal
end
