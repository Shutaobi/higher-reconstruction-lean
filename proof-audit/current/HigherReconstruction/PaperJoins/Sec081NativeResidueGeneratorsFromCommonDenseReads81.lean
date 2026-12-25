import HigherReconstruction.PaperJoins.Sec081NativeLineIsoFromCompatibleResidueGenerators81

/-! The equality of two original local relative residues may first be
verified on their common dense domain of rational expression.  Injectivity
of restriction of the genuine line to that domain is a standard
torsion-free/localization fact.  This constructs the full pairwise
compatibility needed for the ordinary sheaf gluing proof; it does not
assume an equality on the whole overlap. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u v
set_option autoImplicit false
variable {X : Scheme.{u}} (L : X.Modules)
variable {I : Type v} (U : I → X.Opens)

/-- The specified restrictions into actual common opens are injective;
the arithmetic residue calculation reads the same section there.
In the original integral smooth graph one takes the common regular
domain of the literal rational residue. -/
def nativeActualCompatibleLineGeneratorsOfCommonReads81
    (s : ∀ i, chartSections (U i) L)
    (basis : ∀ i (V : X.Opens) (h : V ≤ U i),
      Function.Bijective (fun r : chartRing V => r •
        nativeActualSectionsRestriction (U i) V h L (s i)))
    (D : I → I → X.Opens) (hD : ∀ i j, D i j ≤ U i ⊓ U j)
    (inj : ∀ i j, Function.Injective
      (nativeActualSectionsRestriction (U i ⊓ U j) (D i j) (hD i j) L))
    (read : ∀ i j,
      nativeActualSectionsRestriction (U i) (D i j) ((hD i j).trans inf_le_left) L (s i) =
      nativeActualSectionsRestriction (U j) (D i j) ((hD i j).trans inf_le_right) L (s j)) :
    NativeActualCompatibleLineGenerators81 L U where
  gen := s
  localBasis := basis
  pair := by
    intro i j
    apply inj i j
    rw [← nativeActualSectionsRestriction_comp_apply, ← nativeActualSectionsRestriction_comp_apply]
    exact read i j

#print axioms nativeActualCompatibleLineGeneratorsOfCommonReads81
end HigherReconstruction.D5ActualAffine
end
