import HigherReconstruction.HHCOSOver
import HigherReconstruction.HHCOSApplications

/-!
# Necessity of the simple-Ext test for a path with a fixed coefficient label

A raw dg path need not have nonpositive or finitely generated middle
objects. Only use the endpoint presentations. Neither the adjunction
nor the Postnikov induction enters this direction.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open scoped TensorProduct
open DGSide Rebase

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q] (φ : R ≃ₐ[k] S)
  {M : Model k A R} {N : Model k B S} {U : Model k J S}

variable {Q₁ J₁ : Type u} [Ring Q₁] [Algebra k Q₁] {U₁ : Model k J₁ R}
  {P₁ : DGSide U₁ Q₁} {P₂ : DGSide U Q}
  (t : Transition M U₁) (s : Transition N U)
  (qi : Function.Bijective (Unary.onH (M.d₁_unary U₁ t.amap)))
  (qi' : Function.Bijective (Unary.onH (N.d₁_unary U s.amap)))
  (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0)


include qi qi' m n in
theorem Over.matrix (L : Resolutions P₁) (L' : Resolutions P₂)
    (p : Over φ P₁ P₂) (r : ℤ) : matrices φ L L' r := by
  obtain ⟨F⟩ := Over.toIso t s m n qi qi' p
  apply (Rebase.matrix_iff φ L L' r).mp
  intro i
  exact (dgExtIso L (resolutions φ L') t (transition φ s) qi (quasi φ s qi')
    m n F.forward F.backward F.inv F.inv' i r).finrank_eq

variable {Z : Type u} [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [Module.Finite Z R] (I : Ideal Z) (hI : I ≤ Ideal.jacobson ⊥)
  (residue : Function.Surjective (algebraMap k (Z ⧸ I)))

include qi qi' m n hI residue in
theorem Over.matches (p : Over φ P₁ P₂) (r : ℤ) : Matches φ P₁ P₂ r :=
  (matches_iff φ (Intrinsic.canonical P₁) (Intrinsic.canonical P₂) I hI residue).mpr
    (Over.matrix φ t s qi qi' m n _ _ p r)

end HigherReconstruction.HHPrimitive.COS
