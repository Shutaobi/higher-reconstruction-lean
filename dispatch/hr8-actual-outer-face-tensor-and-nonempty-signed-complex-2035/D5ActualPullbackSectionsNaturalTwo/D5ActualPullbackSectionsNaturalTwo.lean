import D5ActualPullbackSectionsNatural

/-! Restrict the naturality adapter to two genuinely affine opens.
The original natural unit is defined on all opens, but its sections
need tensor comparisons only on these two opens. No global section
base-change formula is assumed here. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}}

theorem nativeActualPullbackSections_square_two_opens
    (g : Y ⟶ X) (T : X.Modules) (T' : Y.Modules)
    (U V : X.Opens) (h : V ≤ U) (h' : g ⁻¹ᵁ V ≤ g ⁻¹ᵁ U)
    (PU : NativeActualChartModulePullback g U T T') (PV : NativeActualChartModulePullback g V T T')
    (η : T.val.presheaf ⟶ nativeActualSectionsOnPreimages g T')
    (readU : ∀ x : chartSections U T, η.app (op U) x = PU.sections x)
    (readV : ∀ x : chartSections V T, η.app (op V) x = PV.sections x)
    (x : chartSections U T) :
    PV.sections (nativeActualSectionsRestriction U V h T x) =
      nativeActualSectionsRestriction (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) h' T' (PU.sections x) := by
  let f : op U ⟶ op V := (homOfLE h).op
  let G := (TopologicalSpace.Opens.map g.base).op
  have face : G.map f = (homOfLE h').op := Subsingleton.elim _ _
  have n := congrArg
    (fun k : T.val.presheaf.obj (op U) ⟶ (nativeActualSectionsOnPreimages g T').obj (op V) => k x)
    (η.naturality f)
  change η.app (op V) ((T.val.presheaf.map f) x) =
    (T'.val.presheaf.map (G.map f)) (η.app (op U) x) at n
  rw [face, readV, readU] at n
  exact n

#print axioms nativeActualPullbackSections_square_two_opens
end HigherReconstruction.D5ActualAffine
end
