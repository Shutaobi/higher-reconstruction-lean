import HigherReconstruction.HHRebaseArrow

/-!
# The projection to H⁰ multiplies unsuspended binary products

For suspended degree −1 on the left the sign is negative and cancels
the sign in the projection law. If either degree is less than −1,
the product is killed for degree reasons. This does not require a
basis of the underlying degree-zero algebra closed under multiplication.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Rebase
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open scoped TensorProduct

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q] (φ : R ≃ₐ[k] S)
  {M : Model k A R} {N : Model k B S} {U : Model k J S}


theorem proj_atom (M : Model k A R) (a b : A) :
    M.proj (targetPair M.g M.m (Finsupp.single a 1) (Finsupp.single b 1)) =
      M.proj (Finsupp.single a 1) * M.proj (Finsupp.single b 1) := by
  have wt (c : A) (hc : c ∈ (targetPair M.g M.m
      (Finsupp.single a 1) (Finsupp.single b 1)).support) :
      M.g c = M.g a + M.g b + 1 := out_weight (Layer.prodAtom M _ a b rfl) hc
  by_cases ha : M.g a = -1
  · by_cases hb : M.g b = -1
    · have pair := pair_sign (h:=M.g) (corestrict.comp (insertionBar M.g M.m)) a b
      have read : (corestrict.comp (insertionBar M.g M.m)) (word [a,b]) = M.m [a,b] := by
        rw [corestrict_insertion,taylor_word]
      rw [read,ha,sign_neg_one,neg_one_smul] at pair
      have h := M.projPair a b ha hb
      rw [pair,map_neg,neg_inj] at h
      exact h
    · rw [M.projGrade _ hb,mul_zero]
      apply M.proj_kill
      intro c hc
      have h := wt c hc
      omega
  · rw [M.projGrade _ ha,zero_mul]
    apply M.proj_kill
    intro c hc
    have h := wt c hc
    have hx := M.nonpos a
    have hy := M.nonpos b
    omega

theorem proj_product (M : Model k A R) (x y : Letters k A) :
    M.proj (targetPair M.g M.m x y) = M.proj x * M.proj y := by
  let L := (targetPair M.g M.m).compr₂ M.proj
  let H := (LinearMap.mul k R).compl₁₂ M.proj M.proj
  have h : L = H := by
    apply ext_letter
    intro a
    apply ext_letter
    exact fun b => proj_atom M a b
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

end HigherReconstruction.HHPrimitive.Rebase
