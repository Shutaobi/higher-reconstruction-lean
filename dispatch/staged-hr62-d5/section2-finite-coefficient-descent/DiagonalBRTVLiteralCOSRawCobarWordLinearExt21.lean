import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarWordCoordinates21
import HigherReconstruction.HHBarMap

/-! Exact linear extensionality on all the original raw cobar words.
The existing free/monoid-algebra coordinate equivalence and the old
finite-support word extensionality retain the empty list as well. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular
variable (K : Type) [Field K] (J : ℤ → Type)

theorem rawCobBlockWordLinear_ext21 {M : Type} [AddCommMonoid M] [Module K M]
    (f g : RawBlockAlgebra21 K J →ₗ[K] M)
    (h : ∀ w : List (NonemptyBlock21 J), f (rawCobBlockWord21 K w) = g (rawCobBlockWord21 K w)) :
    f = g := by
  let e := rawCobWordCoordinates21 K J
  let F : Words K (NonemptyBlock21 J) →ₗ[K] M := f.comp e.symm.toLinearEquiv.toLinearMap
  let G : Words K (NonemptyBlock21 J) →ₗ[K] M := g.comp e.symm.toLinearEquiv.toLinearMap
  have hFG : F = G := by
    apply HHBarMap.ext_word
    intro w
    have he : e.symm (word w) = rawCobBlockWord21 K w := by
      apply e.injective
      rw [AlgEquiv.apply_symm_apply]
      exact (rawCobWordCoordinates_word21 (k:=K) w).symm
    change f (e.symm (word w)) = g (e.symm (word w))
    rw [he]
    exact h w
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun hFG (e x)
  change f (e.symm (e x)) = g (e.symm (e x)) at hx
  rw [AlgEquiv.symm_apply_apply] at hx
  exact hx

#print axioms rawCobBlockWordLinear_ext21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
