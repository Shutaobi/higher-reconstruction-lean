import D5ActualSameOriginalAffineEndRingOnOpen
import D5ActualRelativePullbackProjectionFace
import D5ActualSectionEndExistsLocalizedOpen

/-! The genuine old O projection and inclusion give a compatible
projector on each true target End face. No global target p, target
projector, or equality of the two marks is assumed here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {T V : Y.Modules}

def actualPullbackOldAffineMarkOnOpen
    (W : X.Opens) (j : nativeStructureModule X ⟶ U) (p : U ⟶ nativeStructureModule X)
    (η : NativeActualRelativeSectionUnit g U T) (base : η.IsActualAffineBaseChange W)
    {L : Y.Opens} (same : g ⁻¹ᵁ W = L) :
    NativeActualEndOnOpen T L := by
  subst L
  exact actualPullbackOldAffineMark W j p η base

theorem actualPullbackOldAffineMarkOnOpen_face
    (η : NativeActualRelativeSectionUnit g U T) (j : nativeStructureModule X ⟶ U) (p : U ⟶ nativeStructureModule X)
    {W J : X.Opens} (h : J ≤ W)
    (baseW : η.IsActualAffineBaseChange W) (baseJ : η.IsActualAffineBaseChange J)
    {L M : Y.Opens} (sameL : g ⁻¹ᵁ W = L) (sameM : g ⁻¹ᵁ J = M) (h' : M ≤ L)
    (S : Submonoid (Y.presheaf.obj (op L)))
    (rLoc : NativeActualRingLocalizes L M h' S)
    (mLoc : NativeActualModuleLocalizes L M h' T S)
    (r : NativeActualEndLocalization L M h' T S) :
    r.map (actualPullbackOldAffineMarkOnOpen W j p η baseW sameL) =
      actualPullbackOldAffineMarkOnOpen J j p η baseJ sameM := by
  subst L
  subst M
  let L := g ⁻¹ᵁ W
  let M := g ⁻¹ᵁ J
  let z := actualPullbackOldAffineMark W j p η baseW
  let y := actualPullbackOldAffineMark J j p η baseJ
  let l := nativeActualSectionsRestriction L M h' T
  let A := η.pulledUnitInclusion j
  let pL := η.pulledProjectionOnAffine W baseW p
  let pM := η.pulledProjectionOnAffine J baseJ p
  let ρ := nativeActualOpenRingRestriction L M h'
  obtain ⟨a, _, unique⟩ := nativeActualSectionEnd_existsUnique_on_localizedOpen
    L M h' T S rLoc mLoc z
  change r.map z = y
  refine (unique _ (r.reads z)).trans ((unique _ ?_).symm)
  intro x
  have hp : pM (l x) = ρ (pL x) := η.pulledProjectionOnAffine_face W J h h' baseW baseJ p x
  have hj : A.val.app (op M) (ρ (pL x)) = l (A.val.app (op L) (pL x)) :=
    PresheafOfModules.naturality_apply A.val (homOfLE h').op (pL x)
  change A.val.app (op M) (pM (l x)) = l (A.val.app (op L) (pL x))
  rw [hp]
  exact hj

theorem actualSameOriginalAffineEndRingEquivOnOpen_preserves_mark
    (W : X.Opens) (j : nativeStructureModule X ⟶ U) (p : U ⟶ nativeStructureModule X)
    (η₁ : NativeActualRelativeSectionUnit g U T) (η₂ : NativeActualRelativeSectionUnit g U V)
    (h₁ : η₁.IsActualAffineBaseChange W) (h₂ : η₂.IsActualAffineBaseChange W)
    {L : Y.Opens} (same : g ⁻¹ᵁ W = L) :
    actualSameOriginalAffineEndRingEquivOnOpen W η₁ η₂ h₁ h₂ same
      (actualPullbackOldAffineMarkOnOpen W j p η₁ h₁ same) =
    actualPullbackOldAffineMarkOnOpen W j p η₂ h₂ same := by
  subst L
  exact actualSameOriginalAffineEndRingEquiv_retains_projector W η₁ η₂ h₁ h₂ j p

#print axioms actualPullbackOldAffineMarkOnOpen_face
#print axioms actualSameOriginalAffineEndRingEquivOnOpen_preserves_mark
end HigherReconstruction.D5ActualAffine
end
