import D5ActualOriginalKarWireMarkedScalar

/-! The actual geometric extending corner is the ring of global
structure sections of this same old scheme. The equality with the
full contracted Wire ring would additionally use bijectivity of
the actual old contraction's Γ map, not of a completed model. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualOriginalKarMarkedChoice
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas
open Moment.Transfer.Extending.AffinePresentation

universe u
variable {K : Type u} [Field K] [CharZero K]
variable {U : (independentOldRawScheme K).Modules} (D : NativeActualOriginalKarMarkedChoice U)

abbrev OldGlobalStructure (K : Type u) [Field K] [CharZero K] :=
  chartRing (⊤ : (independentOldRawScheme K).Opens)

def actualOldGlobalStructureCornerScalar : OldGlobalStructure K →+* IdempotentCorner.Carrier D.actualWireE0 := by
  letI : Algebra (OldGlobalStructure K) (End U) :=
    nativeActualGlobalEndBaseAlgebra (RingHom.id (OldGlobalStructure K)) U
  exact IdempotentCorner.scalar D.actualWireE0 (OldGlobalStructure K)

theorem actualOldGlobalStructureCornerScalar_val (a : OldGlobalStructure K) :
    (D.actualOldGlobalStructureCornerScalar a).val =
      nativeActualGlobalEnd_scalarRingHom U a * D.actualWireE0 := by
  letI : Algebra (OldGlobalStructure K) (End U) :=
    nativeActualGlobalEndBaseAlgebra (RingHom.id (OldGlobalStructure K)) U
  exact IdempotentCorner.scalar_val D.actualWireE0 (OldGlobalStructure K) a

theorem actualOldGlobalStructureCornerScalar_O_read (a : OldGlobalStructure K) :
    (D.actualOldGlobalStructureCornerScalar a).val =
      (originalCechGlobalScalarCorner D.unit D.projection D.isSplit D.actualWireE0 D.actualWireE0_reads a).val :=
  (D.actualOldGlobalStructureCornerScalar_val a).trans
    (originalCechGlobalScalarCorner_global_read D.unit D.projection D.isSplit D.actualWireE0 D.actualWireE0_reads a).symm

def actualOldGlobalStructureCornerEquiv : OldGlobalStructure K ≃+* IdempotentCorner.Carrier D.actualWireE0 := by
  let h := originalCechGlobalScalarCorner D.unit D.projection D.isSplit D.actualWireE0 D.actualWireE0_reads
  refine RingEquiv.ofBijective D.actualOldGlobalStructureCornerScalar ⟨?_, ?_⟩
  · intro a b hab
    apply h.injective
    apply Subtype.ext
    exact (D.actualOldGlobalStructureCornerScalar_O_read a).symm.trans
      ((congrArg (fun x : IdempotentCorner.Carrier D.actualWireE0 => x.val) hab).trans
        (D.actualOldGlobalStructureCornerScalar_O_read b))
  · intro x
    have hx : D.actualWireE0 ≫ x.val ≫ D.actualWireE0 = x.val := by
      change D.actualWireE0 * x.val * D.actualWireE0 = x.val
      rw [x.property.1, x.property.2]
    obtain ⟨a, ha⟩ := h.surjective ⟨x.val, hx⟩
    refine ⟨a, Subtype.ext ?_⟩
    exact (D.actualOldGlobalStructureCornerScalar_O_read a).trans (congrArg Subtype.val ha)

theorem actualOldGlobalStructureCornerEquiv_reads_wire (w : HROriginalWireBase.Surface K) :
    D.actualOldGlobalStructureCornerEquiv (nativeActualContractionGammaHom (independentOldRawWireProjection K) w) =
      D.actualWireCornerScalar w := by
  apply Subtype.ext
  exact (D.actualOldGlobalStructureCornerScalar_val _).trans (D.actualWireCornerScalar_val w).symm

#print axioms actualOldGlobalStructureCornerEquiv
#print axioms actualOldGlobalStructureCornerEquiv_reads_wire
end HigherReconstruction.D5ActualAffine.NativeActualOriginalKarMarkedChoice
end
