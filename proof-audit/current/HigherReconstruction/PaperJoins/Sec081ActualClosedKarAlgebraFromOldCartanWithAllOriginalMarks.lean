import HigherReconstruction.PaperJoins.Sec081OriginalClosedScalarRingEquivOnTimeCut
import HigherReconstruction.PaperJoins.Sec081OriginalTimeCutReadsAllOldKarArrows
import D5ActualPublishedCentralEndFromOriginalTilting
import D5ActualIndependentOldChosenBundleCompletedPointing

/-! No closed-fibre presentation is chosen on the completed sheaf. Produce
its own closed scalar algebra directly from the zero-Cartan path, with
the ring equivalence reading every single original Kar endomorphism. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
open IsLocalRing
universe u
variable {S A B : Type u} [CommRing S] [IsLocalRing S] [Ring A] [Algebra S A] [Ring B] [Algebra S B]
private theorem mapClosedScalarMemberKar81 (F : A →ₗ[S] B) (x : A)
    (h : x ∈ originalAlgebraClosedScalarIdeal81 S A) : F x ∈ originalAlgebraClosedScalarIdeal81 S B := by
  change x ∈ maximalIdeal S • (⊤ : Submodule S A) at h
  change F x ∈ maximalIdeal S • (⊤ : Submodule S B)
  refine Submodule.smul_induction_on
    (p := fun z => F z ∈ maximalIdeal S • (⊤ : Submodule S B)) h ?_ ?_
  · intro r hr z _
    rw [F.map_smul]
    exact Submodule.smul_mem_smul hr (show F z ∈ (⊤ : Submodule S B) from trivial)
  · intro a b ha hb
    rw [F.map_add]
    exact (maximalIdeal S • (⊤ : Submodule S B)).add_mem ha hb

def originalClosedScalarAlgTransport81 (e : A ≃ₐ[S] B) :
    (A ⧸ originalAlgebraClosedScalarIdeal81 S A) ≃+* (B ⧸ originalAlgebraClosedScalarIdeal81 S B) := by
  let p := Ideal.quotientMap (originalAlgebraClosedScalarIdeal81 S B) e.toRingEquiv.toRingHom
    (I := originalAlgebraClosedScalarIdeal81 S A) (fun {x} hx => mapClosedScalarMemberKar81 e.toLinearMap x hx)
  apply RingEquiv.ofBijective p
  constructor
  · apply (injective_iff_map_eq_zero p).2
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ (e a) = 0 at hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (e.symm_apply_apply a) ▸ mapClosedScalarMemberKar81 e.symm.toLinearMap (e a)
      (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  · intro y
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ (e.symm b), congrArg (Ideal.Quotient.mk _) (e.apply_symm_apply b)⟩

end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time

namespace HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
open AlgebraicGeometry CategoryTheory Opposite IsLocalRing
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open HROriginalKMOriginalCartanBase HROriginalKMIndependentOldRawAtlas
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld HROriginalKMSixCompletedToArc
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut HROriginalPublishedIndependentArc
open Moment.Transfer.GeometryMap.Reduction
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.local_ring
universe u
set_option autoImplicit false
set_option maxRecDepth 6900
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 165000
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i ^ 2 = -1}
variable [IsLocalRing (centralRing K)]
variable {U : (independentOldRawScheme K).Modules} {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
variable (P : NativeD5WholeCentralSameOriginalUnits K c i hi
    (U:=U) (U₀:=U₀) (T:=T) (V₀:=V₀) (Vt:=Vt))

theorem originalCompletedKappaIsTheOldCartanKappaWithAllKarMarks81
    (hc : P.oldToCompleted.IsCanonicalPullbackUnit)
    (f₀ : ∀ a, NativeActualTPointwiseSplit V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a))
    (ft : ∀ a, NativeActualTPointwiseSplit Vt (nativeD5PublishedCentralOrderedAtlas K c i hi a))
    (T₁ : (originalSixArcGlued K c).Modules)
    (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) (nativeD5IndependentOldTransportedBundle K U) T₁)
    (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁
      (nativeD5PublishedBundleAsNative K c i hi T))
    (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
    (point₀ : ∀ a, NativeActualTPointwiseSplit (nativeD5IndependentOldTransportedBundle K U) (nativeD5OriginalSixOrderedAtlas K a))
    (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
    (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (hη : ∀ (s : Finset (Fin 6)), s.Nonempty →
      P.completedToCentral.IsActualAffineBaseChange (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s))
    (hCanon : P.completedToCentral.IsCanonicalPullbackUnit)
    {D : Type*} [Category D] (embed : (literalSixChartScheme K).Modules ⥤ D) {S : ℤ → D ⥤ D}
    (tilts : Tilts S (embed.obj (nativeD5IndependentOldTransportedBundle K U)))
    (realCech :
      let P := nativeD5OriginalSixLocalizedFaces K (nativeD5IndependentOldTransportedBundle K U) point₀
      let Ω := nativeD5OriginalSixOrderedAtlas K
      let a := nativeActualContractionGammaHom (nativeD5SixToActualCartan K)
      letI : ∀ s, Algebra (OriginalParameters K) (NativeActualCechEndSlot Ω (nativeD5IndependentOldTransportedBundle K U) s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection Ω s) (nativeD5IndependentOldTransportedBundle K U)
      let r := (P.nonemptyRestrictions a).asStrict.edges
      ∀ n : ℕ, (embed.obj (nativeD5IndependentOldTransportedBundle K U) ⟶ (S ((n : ℤ) + 1)).obj (embed.obj (nativeD5IndependentOldTransportedBundle K U))) ≃
        positive (delta r 0) (fun k => delta r (k+1)) n)
    :
    letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCompletedGammaForTimeCut K c i hi) T
    letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
    ∃ e : ((End T) ⧸ originalAlgebraClosedScalarIdeal81 (Local.BaseRing c) (End T)) ≃+*
        ((End V₀) ⧸ originalAlgebraClosedScalarIdeal81 (centralRing K) (End V₀)),
      ∀ (g : End U), e (Ideal.Quotient.mk _ (P.oldToCompleted.originalCanonicalEndRingHom81 hc g)) =
        Ideal.Quotient.mk _ (P.actualCentralOrigZeroEndHom f₀ g) := by
  let a := nativeD5PublishedCompletedGammaForTimeCut K c i hi
  let b := nativeD5PublishedCentralGamma K c i hi
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI := nativeActualGlobalEndBaseAlgebra b V₀
  letI := nativeActualGlobalEndBaseAlgebra b Vt
  obtain ⟨cut,reads⟩ := nativeD5PublishedCentralEndSpecialization_from_originalTilting
    K c i hi (nativeD5IndependentOldTransportedBundle K U) T₁ T Vt η₁ η₂ aff₁ aff₂ point₀ point₁ point ft
    P.completedToCentral hη embed tilts realCech
  let Z := P.actualCentralEndAlgEquiv f₀ ft
  let eqt := originalClosedScalarRingEquivOnTimeCut81 (timeMap c)
    (Local.in_maximal c (Local.time c) (by simp)) cut
  let eqz := originalClosedScalarAlgTransport81 Z.symm
  refine ⟨eqt.trans eqz, ?_⟩
  intro g
  have t := P.originalLiteralTCutReadsEveryOldArrow81 point ft hη hc hCanon cut reads g
  have z : Z.symm (P.actualCentralTimeEndHom ft g) = P.actualCentralOrigZeroEndHom f₀ g :=
    (congrArg Z.symm (P.actualCentralEndAlgEquiv_reads_all_oldEnd f₀ ft g).symm).trans (Z.symm_apply_apply _)
  change Ideal.Quotient.mk _ (Z.symm (cut.red (P.oldToCompleted.originalCanonicalEndRingHom81 hc g))) = _
  exact congrArg (Ideal.Quotient.mk _) ((congrArg Z.symm t).trans z)

#print axioms originalCompletedKappaIsTheOldCartanKappaWithAllKarMarks81
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
