import D5GeoKMUniversalOriginalRawMixedFrameDenseKernel
import D5GeoKMUniversalOriginalRawMixedFrameParityCocycle

/-! Transport every actual localized dense graph read under the literal
first-and-residual switch. Frame flags false/true mean u/v. The rings
already invert the first ratio, so this statement is on the actual
mixed common open only, not on a same-side triple before first overlap. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open UniversalResidual RawProjectiveMixedSwitch
universe u v

private theorem readUnderToggles
    {A : Type u} [CommRing A] {B : Type v} [CommRing B]
    (κ ψ : A →+* A) (F G : A →+* B)
    (hinv : κ.comp κ = RingHom.id A) (hcomm : κ.comp ψ = ψ.comp κ)
    (hr : G.comp ψ = F) (firstA firstB : Bool) :
    (if firstB then G else G.comp κ).comp
      ((if decide (firstA ≠ firstB) then κ else RingHom.id A).comp ψ) =
      (if firstA then F else F.comp κ) := by
  have hi (x : A) : κ (κ x) = x := DFunLike.congr_fun hinv x
  have hc (x : A) : κ (ψ x) = ψ (κ x) := DFunLike.congr_fun hcomm x
  have he (x : A) : G (ψ x) = F x := DFunLike.congr_fun hr x
  apply RingHom.ext
  intro x
  cases firstA <;> cases firstB
  · change G (κ (ψ x)) = F (κ x)
    rw [hc, he]
  · change G (κ (ψ x)) = F (κ x)
    rw [hc, he]
  · change G (κ (κ (ψ x))) = F x
    rw [hi, he]
  · change G (ψ x) = F x
    exact he x

variable (K : Type u) [Field K] [CharZero K]

local instance mixedRawFullFrameCoefficientRing : CommRing (FirstRawProjectiveReciprocal K) :=
  inferInstanceAs (CommRing (Localization.Away (firstFullWireRatio K)))

abbrev actualRawProjectiveFrameDense (a : RawOriginalProjectiveFrame) (J : Finset (Fin 4)) :
    ActualRawMixedFrameAmbient K J →+* OldVDenseU K :=
  if a.firstV then actualRawMixedVFrameDense K a.residual J else actualRawMixedUFrameDense K a.residual J

private theorem actualRawProjectiveFrameDense_v_normal (a : RawOriginalProjectiveFrame) (J : Finset (Fin 4)) :
    actualRawProjectiveFrameDense K a J =
      (if a.firstV then actualRawMixedVFrameDense K a.residual J else
        (actualRawMixedVFrameDense K a.residual J).comp (actualRawMixedFirst K J)) := by
  rcases a with ⟨b, f⟩
  cases b
  · exact (actualRawMixedFirst_same_dense_read K f J).symm
  · rfl

theorem actualRawProjectiveFrameTransition_same_dense
    (a b : RawOriginalProjectiveFrame) (J : Finset (Fin 4))
    (hab : originalVFrameDiff a.residual b.residual ⊆ J) :
    (actualRawProjectiveFrameDense K b J).comp (actualRawProjectiveFrameTransition K a b J) =
      actualRawProjectiveFrameDense K a J := by
  let A := ActualRawMixedFrameAmbient K J
  let κ : A →+* A := actualRawMixedFirst K J
  let L := originalVFrameDiff a.residual b.residual
  let ψ : A →+* A := actualRawMixedResidual K J L
  let F : A →+* OldVDenseU K := actualRawMixedVFrameDense K a.residual J
  let G : A →+* OldVDenseU K := actualRawMixedVFrameDense K b.residual J
  have hinv : κ.comp κ = RingHom.id A :=
    coefficientChange_involutive (FirstRawProjectiveReciprocal K) (firstRawProjectiveFlip K)
      (firstRawProjectiveFlip_roundtrip K) J
  have hcomm : κ.comp ψ = ψ.comp κ := actualRawMixedFirstResidual_commute K J L hab
  have hread : G.comp ψ = F := actualRawMixedVResidual_same_dense_read K a.residual b.residual J hab
  rw [actualRawProjectiveFrameDense_v_normal K b J, actualRawProjectiveFrameDense_v_normal K a J]
  change (if b.firstV then G else G.comp κ).comp
    ((if decide (a.firstV ≠ b.firstV) then κ else RingHom.id A).comp ψ) =
    (if a.firstV then F else F.comp κ)
  exact readUnderToggles κ ψ F G hinv hcomm hread a.firstV b.firstV

theorem actualRawProjectiveFrameTransition_same_kernel
    (a b : RawOriginalProjectiveFrame) (J : Finset (Fin 4))
    (hab : originalVFrameDiff a.residual b.residual ⊆ J) :
    Ideal.comap (actualRawProjectiveFrameTransition K a b J)
      (RingHom.ker (actualRawProjectiveFrameDense K b J)) =
    RingHom.ker (actualRawProjectiveFrameDense K a J) := by
  rw [RingHom.comap_ker, actualRawProjectiveFrameTransition_same_dense K a b J hab]

#print axioms actualRawProjectiveFrameTransition_same_dense
#print axioms actualRawProjectiveFrameTransition_same_kernel

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
