import Mathlib.AlgebraicGeometry.Gluing

/-!
# The same chosen open cover after the original arc and completion

The two pullback cover operations are the native mathlib operation. Thus the
index is not selected afresh, and both its maps to the original chart and its
map to the actual original family can be read from the same composite square.
Here C is the contraction target of the arc family, not the parameter scheme H.
-/

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.HROriginalKMCoverPullback

universe u v

noncomputable section

variable {KM H E C R : Scheme.{u}}
variable (𝒰 : OpenCover.{v} KM) (p : KM ⟶ H) (arc : E ⟶ H) [HasPullback p arc]
variable (s : pullback p arc ⟶ C) (comp : R ⟶ C) [HasPullback s comp]

abbrev afterArc : OpenCover.{v} (pullback p arc) :=
  𝒰.pullback₁ (pullback.fst p arc)

abbrev afterCompletion : OpenCover.{v} (pullback s comp) :=
  (afterArc 𝒰 p arc).pullback₁ (pullback.fst s comp)

abbrev completedToArcChart (i : 𝒰.I₀) :
    (afterCompletion 𝒰 p arc s comp).X i ⟶ (afterArc 𝒰 p arc).X i :=
  (afterArc 𝒰 p arc).pullbackHom (pullback.fst s comp) i

abbrev arcToOriginalChart (i : 𝒰.I₀) : (afterArc 𝒰 p arc).X i ⟶ 𝒰.X i :=
  𝒰.pullbackHom (pullback.fst p arc) i

theorem completed_chart_open (i : 𝒰.I₀) :
    IsOpenImmersion ((afterCompletion 𝒰 p arc s comp).f i) :=
  inferInstance

theorem completed_cover :
    (⨆ i, ((afterCompletion 𝒰 p arc s comp).f i).opensRange) = ⊤ :=
  (afterCompletion 𝒰 p arc s comp).iSup_opensRange

theorem completedToOriginalChart_square (i : 𝒰.I₀) :
    (afterCompletion 𝒰 p arc s comp).f i ≫ pullback.fst s comp ≫ pullback.fst p arc =
      completedToArcChart 𝒰 p arc s comp i ≫ arcToOriginalChart 𝒰 p arc i ≫ 𝒰.f i := by
  have h₁ := (afterArc 𝒰 p arc).pullbackHom_map (pullback.fst s comp) i
  have h₂ := 𝒰.pullbackHom_map (pullback.fst p arc) i
  calc
    _ = completedToArcChart 𝒰 p arc s comp i ≫ (afterArc 𝒰 p arc).f i ≫
          pullback.fst p arc := by
      simpa only [Category.assoc] using congrArg (fun f => f ≫ pullback.fst p arc) h₁.symm
    _ = _ := by rw [← h₂]

end

end AlgebraicGeometry.Scheme.HROriginalKMCoverPullback

#print axioms AlgebraicGeometry.Scheme.HROriginalKMCoverPullback.completed_chart_open
#print axioms AlgebraicGeometry.Scheme.HROriginalKMCoverPullback.completed_cover
#print axioms AlgebraicGeometry.Scheme.HROriginalKMCoverPullback.completedToOriginalChart_square
