import HigherReconstruction.PaperJoins.Sec081KMActualConcretePrintedGraphSource81

/-! At the concrete printed KM source the underlying scheme is already the
literal independently glued old model, with its actual original projection.
Therefore the genuine source bundle, its actual derived category, and its
tilting statement can be used **on that very model**. An auxiliary derived
pull/push adjunction along an old-model automorphism and its unit are not
necessary inputs. The only marked algebra input is Kar19's presentation on
this specified normalized source, before restriction to any arc. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.KarMarkedSourceIso81
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalCartanBase
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open Moment.Transfer.Extending
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
universe u v w
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 280000
variable {K : Type u} [Field K] [CharZero K]

/-- On the actual printed KM source the existing named Kar split basic
bundle is the very same old U. Rebase its own independently given
marked path algebra; do not require an old-model End presentation. -/
def actualKMPrintedSourceKarMarkedChoice
    {P : Type u} [Ring P] [Algebra (ActualCBHAffineTraceBase K) P]
    (D : Extended (signedCartan K) P) (hD : Universal D)
    (U : (actualKMPrintedOverWire K).carrier.Modules)
    (j : nativeStructureModule (actualKMPrintedOverWire K).carrier ⟶ U)
    (p : U ⟶ nativeStructureModule (actualKMPrintedOverWire K).carrier)
    (hjp : j ≫ p = 𝟙 _)
    (α :
      letI := sourceTraceEnd (actualKMPrintedOverWire K)
        (readNamedParameter (actualKMPrintedOverWire K)) U
      P ≃ₐ[ActualCBHAffineTraceBase K] (End U)ᵐᵒᵖ)
    (he₀ : MulOpposite.unop (α (D.E none)) = p ≫ j) :
    NativeActualOriginalKarMarkedChoice U := by
  let G := actualKMPrintedOverWire K
  let ρ := readNamedParameter G
  let f := (originalKMFullAffineMomentBaseAlgEquiv K).symm.toRingEquiv
  letI : Algebra (OriginalParameters K) P := Algebra.compHom P f.toRingHom
  letI := sourceTraceEnd G ρ U
  letI := nativeActualOldCartanEndAlgebra U
  let r : P ≃ₐ[OriginalParameters K] (End U)ᵐᵒᵖ :=
    readNamedKarOverCartan G ρ U rfl α
  let D₀ := pullMarkedCoefficients f.toRingHom D
    (MvPolynomial.X : Weyl.Vec (OriginalParameters K)) (fun _ => rfl)
  have hD₀ : Universal D₀ :=
    universal_restrict_equivalent_parameter f D hD
      (MvPolynomial.X : Weyl.Vec (OriginalParameters K)) (fun _ => rfl)
  refine { unit := j
           projection := p
           isSplit := hjp
           namedOpposite := imageDiagram D₀ r.toAlgHom
           namedUniversal := imageDiagram_universal D₀ hD₀ r
           namedFree := ?_ }
  exact he₀

/-- Exact common old packet with no extra old-model derived read, unit, or
separate sheaf input. The source's actual degree and shift are the ones
used in the rest of the paper. In the published application K is ℂ and
the actual graph model is the fixed KM simultaneous resolution. -/
def nativeOriginalOldKarChoiceOnConcretePrintedSource81
    {P : Type u} [Ring P] [Algebra (ActualCBHAffineTraceBase K) P]
    (D : Extended (signedCartan K) P) (hD : Universal D)
    (U : (actualKMPrintedOverWire K).carrier.Modules)
    (point : NativeActualTPointwiseSplit U (⊤ : (actualKMPrintedOverWire K).carrier.Opens))
    (j : nativeStructureModule (actualKMPrintedOverWire K).carrier ⟶ U)
    (p : U ⟶ nativeStructureModule (actualKMPrintedOverWire K).carrier)
    (hjp : j ≫ p = 𝟙 _)
    (α :
      letI := sourceTraceEnd (actualKMPrintedOverWire K)
        (readNamedParameter (actualKMPrintedOverWire K)) U
      P ≃ₐ[ActualCBHAffineTraceBase K] (End U)ᵐᵒᵖ)
    (he₀ : MulOpposite.unop (α (D.E none)) = p ≫ j)
    {D₀ : Type v} [Category.{w} D₀]
    (R₀ : NativeActualSchemeDerivedQCRead81 (actualKMPrintedOverWire K).carrier D₀)
    (tilts : Tilts R₀.shift
      (R₀.degree.obj ⟨U,nativeActualAffineQC_of_pointwiseSplit point⟩)) :
    NativeActualCommonOldKarChoice81.{u,v,w} K :=
  { DOldActual := D₀
    oldActualCat := inferInstance
    R₀ := R₀
    U := U
    old := point
    Kar := actualKMPrintedSourceKarMarkedChoice D hD U j p hjp α he₀
    tilts := tilts }

#print axioms actualKMPrintedSourceKarMarkedChoice
#print axioms nativeOriginalOldKarChoiceOnConcretePrintedSource81
end HigherReconstruction.D5ActualAffine.KarMarkedSourceIso81
end
