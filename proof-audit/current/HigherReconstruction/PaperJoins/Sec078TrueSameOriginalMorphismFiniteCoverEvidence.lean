import HigherReconstruction.HR67SameFCrepantMurayamaOriginalSections
import HigherReconstruction.HR67SameFFiniteAffineCechCover
import HigherReconstruction.HR67SameFFiniteStructureCechSheafGlobalCoordinates
import HigherReconstruction.HR67SameFFiniteCechTopRawEquiv
import HigherReconstruction.HR67SameFOriginalJEAugmentCoverSameRows
import HigherReconstruction.JHInput
import HigherReconstruction.PaperJoins.Sec078OriginalMarkedPushendFreeIdealGamma

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite NativeActualRelativeSectionUnit
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Height
open HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve
open HigherReconstruction.ResidueDual.Node.Chart
open OriginalCurveMark

section Rows
variable {X : Scheme.{0}} [CompactSpace X] {R : CommRingCat.{0}}
  (f : X ⟶ Spec R)
local notation "U" => nativeSameFFiniteAffineOpen X
local notation "P" => nativeSameFFiniteStructureCechSheafCochains X
local notation "D" => nativeSameFFiniteStructureCechSheafDifferential X
local notation "G" => nativeSameFFiniteCechSheafGlobalCoordinates f

set_option maxHeartbeats 1200000 in
/-- Actual global evaluation of f_* of the physical sheaf differential,
in the coordinates of the original finite intersections. -/
theorem originalPushedFiniteGlobalCoordinatesDelta78 (n : ℕ)
    (x : chartSections (⊤ : X.Opens) (P n)) :
    letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f U (nativeStructureModule X)
    G (n+1) (((sections78 f).map (D n)).hom x) =
      delta (nativeSameFCechSectionRestrictions f U (nativeStructureModule X)).asStrict.edges n
        (G n x) := by
  letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f U (nativeStructureModule X)
  letI : ∀ s, Module R (NativeSameFFiniteCechStructureSlotTopSections X s) :=
    nativeSameFFiniteCechStructureSlotTopModule f
  let A := nativeSameFFiniteCechTopRawRestrictions f
  let B := nativeSameFCechSectionRestrictions f U (nativeStructureModule X)
  let e := nativeSameFFiniteCechTopRawEquiv f
  let C := nativeSameFFiniteCechSheafSectionCoordinates X (⊤ : X.Opens)
  let y := ((D n).val.app (op (⊤ : X.Opens))).hom x
  have hxy : C (n+1) y = delta A.asStrict.edges n (C n x) := by
    funext q
    exact (nativeSameFFiniteCechSheafSectionCoordinates_delta X ⊤ n x q).trans
      (congrFun (nativeSameFFiniteCechTopRawRestrictions_delta f n (C n x)) q).symm
  have read (i : ℕ) (z : chartSections (⊤ : X.Opens) (P i)) :
      G i z = e i (C i z) := by
    funext q
    exact nativeSameFFiniteCechSheafGlobalCoordinates_apply f i z q
  change G (n+1) y = delta B.asStrict.edges n (G n x)
  calc
    _ = e (n+1) (C (n+1) y) := read (n+1) y
    _ = e (n+1) (delta A.asStrict.edges n (C n x)) := congrArg (e (n+1)) hxy
    _ = delta B.asStrict.edges n (e n (C n x)) :=
      nativeSameFFiniteCechTopRawEquiv_delta f n (C n x)
    _ = _ := congrArg (delta B.asStrict.edges n) (read n x).symm

set_option maxHeartbeats 1200000 in
/-- Both structure rows stored in the same original JEAugment cover,
not an unrelated row isomorphic just on its cohomology. -/
theorem originalPushedFiniteCoverRows78 {L : X.Modules}
    (e : nativeStructureModule X ≅ L) :
    letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
    letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
    letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f U (nativeStructureModule X)
    let C := nativeSameFOriginalJEAugmentCover f U e (nativeSameFFiniteAffineOpen_iSup X)
    (∀ x : chartSections (⊤ : X.Opens) (P 0), G 1 (((sections78 f).map (D 0)).hom x) = C.d₀ (G 0 x)) ∧
    (∀ (n : ℕ) (x : chartSections (⊤ : X.Opens) (P (n+1))),
      G (n+2) (((sections78 f).map (D (n+1))).hom x) = C.d n (G (n+1) x)) := by
  letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
  letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
  letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f U (nativeStructureModule X)
  let C := nativeSameFOriginalJEAugmentCover f U e (nativeSameFFiniteAffineOpen_iSup X)
  have same := nativeSameFOriginalJEAugmentCover_sameRows f U e (nativeSameFFiniteAffineOpen_iSup X)
  dsimp only
  constructor
  · intro x
    rw [same.1]
    exact originalPushedFiniteGlobalCoordinatesDelta78 f 0 x
  · intro n x
    rw [same.2.1 n]
    exact originalPushedFiniteGlobalCoordinatesDelta78 f (n+1) x

#print axioms originalPushedFiniteGlobalCoordinatesDelta78
#print axioms originalPushedFiniteCoverRows78
end Rows

section Evidence
variable {k I : Type} [Field k] [Fintype I] {R : CommRingCat.{0}}
  [Algebra k R] [IsLocalRing R] [IsDomain R]
  {X : Scheme.{0}} [CompactSpace X] (f : X ⟶ Spec R)
  {N : X.Modules} (Q : Equation k I R)
  (four : Fintype.card I = 4) (normal : Normal R)
  (ε : Spec (NativeSameFFractionRing R) ⟶ X)
  (genericSquare : ε ≫ f = Spec.map (nativeSameFFractionMap R))
  (finite : letI : Algebra R (NativeSameFGlobalSectionRing X) :=
      nativeSameFGlobalStructureAlgebra f
    Module.Finite R (NativeSameFGlobalSectionRing X))
  (genericInjective : Function.Injective ε.appTop.hom)
  {omegaB : (Spec R).Modules} {P omegaX : X.Modules}
  (eB : nativeStructureModule (Spec R) ≅ omegaB)
  (eta : NativeActualRelativeSectionUnit f omegaB P)
  (hEta : eta.IsCanonicalPullbackUnit) (nu : P ≅ omegaX)
  (hω : letI : ∀ s, Module R (NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) omegaX s) :=
        nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) omegaX
      let B := nativeSameFCechSectionRestrictions f (nativeSameFFiniteAffineOpen X) omegaX
      ∀ n, Subsingleton (Coh (delta B.asStrict.edges n) (delta B.asStrict.edges (n+1))))
  (p : Push R ((sections78 f).obj N))

set_option maxHeartbeats 1200000 in
/-- The only Sections in this Evidence is the actual original finite cover of f.
The VdB output is the literal same pushforward of N; no independent R-module
or chosen Čech model is introduced by this construction. -/
def originalFiniteCoverEvidence78 : Four.Evidence Q ((sections78 f).obj N) := by
  let U := nativeSameFFiniteAffineOpen X
  let C := nativeSameFFiniteAffineOpen_iSup X
  let S := nativeSameFCrepantMurayamaOriginalSections f U ε
    genericSquare finite genericInjective eB eta hEta nu C
  refine {four := four, normal := normal, sections := S, murayama := ?_, vdb := ?_}
  · exact (nativeSameFCrepantMurayamaOriginalSections_murayama_iff f U ε
      genericSquare finite genericInjective eB eta hEta nu C).2 hω
  · intro _
    exact p

#print axioms originalFiniteCoverEvidence78
end Evidence
end HigherReconstruction.D5ActualAffine
end
