import HigherReconstruction.HHBCLocalization
import HigherReconstruction.PeifferNCCRInput

/-!
## Feeding the same restriction to both dimension calculations

All ambient finiteness, Matlis-duality and global-dimension data are
still assumptions on Λ. The two conclusions for Q now use the same
actual change-of-resolution map. Both the strictly positive bound
and the degree-three delta entry are outputs.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.BCL
open HigherReconstruction.HHPrimitive HigherReconstruction.HHBarMap
  HHBarMap.DGSide COS Rebase Periodic Adjoined IsLocalRing
universe u
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Nontrivial Λ]
  (X : HAdjoin.Data k Λ) [Nontrivial X.words.fragment.H0]
  (T : Type u) [CommRing T] [Algebra k T] [Algebra T Λ] [IsScalarTower k T Λ]
  [IsLocalRing T]
  (bcl : BraunChuangLazarev k) (g : GlobalBound k Λ)
  (E : Type u) [AddCommGroup E] [Module k E] [Module T E] [IsScalarTower k T E]
  [Module.Injective T E] (hull : Matlis.Seed k (maximalIdeal T) E)
  (iw : RightMatlisCY T k Λ E)

include bcl g hull iw in
theorem through_three [Module.Finite T Λ]
    (roots : Block.RootCondition k)
    (residue : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T))) :
    Intrinsic.Above (presentation X) 3 ∧ TopDelta (presentation X) 3 := by
  haveI : Module.Finite T X.words.fragment.H0 := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ T X.words.fragment.boundaries).toLinearMap
    (Ideal.Quotient.mkₐ_surjective T X.words.fragment.boundaries)
  have r := restriction X bcl
  exact ⟨above (presentation X) X.words.fragment.q T residue r g,
    delta (presentation X) X.words.fragment.q T residue r X.words.fragment.q_surjective
      roots (right_cy T k Λ E hull residue iw)⟩

/-- Compatibility with the existing §5 application. No other geometric
or duality inputs are discharged by the localization calculation. -/
def inputs (bcl : BraunChuangLazarev k) (g : GlobalBound k Λ)
    (E : Type u) [AddCommGroup E] [Module k E] [Module T E] [IsScalarTower k T E]
    [Module.Injective T E] (hull : Matlis.Seed k (maximalIdeal T) E)
    (iw : RightMatlisCY T k Λ E) (tr : Transfer (presentation X))
    (L : AlgebraDG k) (bh : Booth (Adjoined.full X) L) (per : PeriodUnit L (-2)) :
    Adjoined.Inputs X T where
  transfer := tr
  bcl := restriction X bcl
  dimension := g
  E := E
  hull := hull
  iw := iw
  L := L
  booth := bh
  period := per

#print axioms through_three
#print axioms inputs
end HigherReconstruction.PeifferBar.NCCR.BCL
end
