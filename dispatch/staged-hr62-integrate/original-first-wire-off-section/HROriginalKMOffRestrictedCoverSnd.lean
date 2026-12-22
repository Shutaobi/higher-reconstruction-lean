import HROriginalKMOffRestrictedCover

/-! Recover the actual second projection of each chart of the
restricted cover, using exactly the pullback object underneath the
certified cover. This is not reconstructed from a different instance. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOffRestrictedCoverSnd
open HROriginalKMOffRestrictedCover
universe u v
variable {T B : Scheme.{u}} {I : Type v} (q : T ⟶ B)
variable (U : I → Scheme.{u}) (j : ∀ i, U i ⟶ B) (hj : ∀ i, IsOpenImmersion (j i))
variable (hc : ∀ x : T, ∃ i, q.base x ∈ Set.range (j i).base)

def relativeCutOpenCover_snd (i : I) :
    (relativeCutOpenCover q U j hj hc).X i ⟶ U i :=
  pullback.snd q (j i)

theorem relativeCutOpenCover_snd_commutes (i : I) :
    (relativeCutOpenCover q U j hj hc).f i ≫ q =
      relativeCutOpenCover_snd q U j hj hc i ≫ j i :=
  relativeCutOpenCover_commutes q U j hj hc i

#print axioms relativeCutOpenCover_snd_commutes
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOffRestrictedCoverSnd
