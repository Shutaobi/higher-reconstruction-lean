import HigherReconstruction.PaperJoins.Sec051OriginalPeifferLHModelTransition
import HigherReconstruction.PaperJoins.Sec051NativeLHTotalUnaryRepresentatives
import HigherReconstruction.PaperJoins.Sec051OriginalPeifferZeroCoordinates
import HigherReconstruction.PeifferThreeData

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress

open BarTriangular BarCoderivation BarVariation HHBarMap HHBarMap.DGSide HHArityCone HHPrimitive
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]

theorem originalPeifferTotalQi51 (F : Anchor.Local.Fibre (originalPeifferCoordinates51 W)) :
    Function.Bijective (Unary.onH ((originalPeifferMinimal51 W F).d₁_unary
      ((basis W).model (augmentation W)) (originalPeifferTransition51 W F).amap)) := by
  let B := basis W
  let U := B.model (augmentation W)
  have hm : (originalPeifferMinimal51 W F).d₁ = 0 := by
    apply HHBarMap.ext_letter
    intro a
    change unary F.m (Finsupp.single a 1) = 0
    rw [unary_single, F.minimal.unary]
  have evald (z : Letters k B.I) : B.ev (U.d₁ z) = -(full W).d (B.ev z) := by
    change B.ev ((B.model (augmentation W)).d₁ z) = _
    rw [B.unary_d (augmentation W), LinearMap.neg_apply, map_neg, B.ev_d]
  apply (Unary.bijective_iff _).mpr
  apply (Unary.minimal_iff hm).mpr
  constructor
  · intro x y e
    change unary F.up.f x = U.d₁ y at e
    apply fibreUpReflectsBoundary51 F x (-B.ev y)
    change B.ev (unary F.up.f x) = (full W).d (-B.ev y)
    rw [e, evald, map_neg]
  · intro y hy
    change U.d₁ y = 0 at hy
    have dh : (full W).d (B.ev y) = 0 := by
      apply neg_eq_zero.mp
      exact (evald y).symm.trans ((congrArg B.ev hy).trans (map_zero _))
    obtain ⟨x,a,ha⟩ := fibreUpCoversCycles51 F (B.ev y) dh
    refine ⟨x,B.ev.symm (-a),?_⟩
    let up : Letters k F.frame.I →ₗ[k] Letters k B.I :=
      unary (originalPeifferTransition51 W F).f
    change up x + U.d₁ (B.ev.symm (-a)) = y
    apply B.ev.injective
    rw [map_add, evald, LinearEquiv.apply_symm_apply, map_neg, neg_neg]
    exact ha

/-- An actual transfer over the *original* marked quotient. The only separately
named input is the field-local strictly unital LH theorem on this very dg algebra. -/
def originalPeifferLHTransfer51 (lh : Anchor.Local.LHInput k) :
    NCCR.Transfer (presentation W) := by
  let F := originalPeifferLHFibre51 W lh
  exact {
    J := F.frame.I
    M := originalPeifferMinimal51 W F
    t := originalPeifferTransition51 W F
    qi := originalPeifferTotalQi51 W F
    m := F.minimal.unary
    coords := originalPeifferZeroCoordinates51 W F
  }

#print axioms originalPeifferTotalQi51
#print axioms originalPeifferLHTransfer51
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
