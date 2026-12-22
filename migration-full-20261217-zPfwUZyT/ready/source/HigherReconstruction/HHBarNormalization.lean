import HigherReconstruction.HHBarNormalize
import HigherReconstruction.HHLinearComparison

/-!
# §4: normalization does not change Hochschild cohomology

The comparison is induced by the literal inclusion, for any unital
bimodule represented by Actions. It does not use the simple-module
classification or the earlier choice of K-projective resolutions.
-/

namespace HigherReconstruction.HHBarMap.Normalization
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open scoped TensorProduct

variable {k A R V : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V] (M : Model k A R) (D : Actions k R V)

open HigherReconstruction.HHArityCone

noncomputable def rawD (p : ℤ) : raw M V p →ₗ[k] raw M V (p+1) :=
  (delta M D).restrict (fun _ h => raw_delta M D h)

noncomputable def full : LinearSystem k where
  V p := ↥(raw M V p)
  d := rawD M D
  sq _ φ := Subtype.ext (delta_sq M D φ.val)

noncomputable def incl : (linearBar M D).Hom (full M D) where
  app p := Submodule.inclusion (normal_le_raw M V p)
  comm _ _ := rfl

theorem incl_injective (p : ℤ) : Function.Injective ((incl M D).forget.onH p) := by
  apply ((incl M D).forget.injective_iff p).mpr
  intro x _ y hy
  change cochains k V M.g M.u (p+1) at x
  change raw M V p at y
  have e : delta M D y.val = x.val := congrArg Subtype.val hy
  have hd : delta M D y.val ∈ cochains k V M.g M.u (p+1) := e.symm ▸ x.property
  obtain ⟨β,_,ht,he⟩ := normalize M D y.property hd
  exact ⟨⟨y.val - delta M D β,ht⟩,Subtype.ext (he.trans e)⟩

theorem incl_surjective (p : ℤ) : Function.Surjective ((incl M D).forget.onH p) := by
  apply ((incl M D).forget.surjective_iff p).mpr
  intro y hy
  change raw M V (p+1) at y
  have e : delta M D y.val = 0 := congrArg Subtype.val hy
  have hd : delta M D y.val ∈ cochains k V M.g M.u ((p+1)+1) := by rw [e]; exact Submodule.zero_mem _
  obtain ⟨β,hβ,ht,he⟩ := normalize M D y.property hd
  rw [Int.add_sub_cancel] at hβ
  refine ⟨⟨y.val - delta M D β,ht⟩,⟨β,hβ⟩,Subtype.ext (he.trans e),Subtype.ext ?_⟩
  change delta M D β + (y.val - delta M D β) = y.val
  abel

theorem incl_bijective (p : ℤ) : Function.Bijective ((incl M D).onH p) :=
  ⟨incl_injective M D p,incl_surjective M D p⟩

/-- Literal cohomology in degree r (three-term slices start at r−1). -/
noncomputable def comparison (r : ℤ) :
    (linearBar M D).H (r-1) ≃ₗ[k] (full M D).H (r-1) :=
  LinearEquiv.ofBijective _ (incl_bijective M D (r-1))

theorem comparison_apply (r : ℤ) (x : (linearBar M D).H (r-1)) :
    comparison M D r x = (incl M D).onH (r-1) x := rfl

#print axioms incl_injective
#print axioms incl_surjective
#print axioms comparison

end HigherReconstruction.HHBarMap.Normalization

