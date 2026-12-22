import D5ActualRelativeSectionUnitFaceReads
import D5ActualRelativeSectionUnitFrame

/-! The same old labelled frame vectors are pulled through each
ordered face by the actual unit. This is a tensor readback, not
a claim that an arbitrary new target open is such an inverse. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {T : X.Modules} {T' : Y.Modules}
variable {I : Type v} [Fintype I] [DecidableEq I]

theorem pullbackFrames_read_face (η : NativeActualRelativeSectionUnit g T T')
    {V W : X.Opens} (h : W ≤ V) (h' : g ⁻¹ᵁ W ≤ g ⁻¹ᵁ V)
    (bv : η.IsActualAffineBaseChange V) (bw : η.IsActualAffineBaseChange W)
    (F : chartSections V T ≃ₗ[X.presheaf.obj (op V)] (I → X.presheaf.obj (op V)))
    (G : chartSections W T ≃ₗ[X.presheaf.obj (op W)] (I → X.presheaf.obj (op W)))
    (read : ∀ i : I, nativeActualSectionsRestriction V W h T (F.symm (Pi.single i 1)) =
      G.symm (Pi.single i 1)) (i : I) :
    nativeActualSectionsRestriction (g ⁻¹ᵁ V) (g ⁻¹ᵁ W) h' T'
      ((η.pullbackFrame V bv F).symm (Pi.single i 1)) =
      (η.pullbackFrame W bw G).symm (Pi.single i 1) := by
  rw [η.pullbackFrame_basisVector V bv F i, η.pullbackFrame_basisVector W bw G i,
    ← η.readRestriction h h']
  exact congrArg (fun x : chartSections W T => η.nat.app (op W) x) (read i)

#print axioms pullbackFrames_read_face
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
