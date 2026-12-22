import D5ActualCechSameCoverTimeCut
import D5ActualCechSameCoverZeroCutAlgebra
import D5ActualCechCentralRestrictionFromEqualizer
import D5ActualCechTargetAugmentationExact

/-! The same imported old tilting augmentation, true paired local
pullbacks, and literal central zero equalizer force the actual End
specialization map and its exact time-scalar kernel. The target is
the supplied actual pullback of the same bundle. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualCechPullbackData
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X Y : Scheme.{u}} {m : ℕ} {g : Y ⟶ X} {U : Fin m → X.Opens}
variable {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}
local notation "V" => nativeActualInverseAtlas g U
local notation "E" => NativeActualCechEndSlot U T
local notation "F" => NativeActualCechEndSlot V T'

theorem actualTimeCutMarkedSpecialization
    (C : NativeActualCechPullbackData g U T T' aX aY)
    (P : NativeActualCechLocalizedFaces U T) (Q : NativeActualCechLocalizedFaces V T')
    (p : Time.FibreMap B A) (hp : algebraMap B A = p.q)
    (cover : (⨆ j, V j) = ⊤)
    (overlap : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData T' (nativeActualCechZeroOpen V s) (nativeActualCechZeroOpen V t))
    (oldAug :
      letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
      letI : ∀ s, Algebra B (E s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
      let e := (P.nonemptyRestrictions aX).asStrict.edges
      Augmented (nativeActualCechOriginalAugmentation T U aX).toLinearMap (delta e 0)
        (fun n => delta e (n+1)))
    (regular :
      letI : ∀ s, Module B (E s) := fun s =>
        (nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T).toModule
      Time.Regular p.t (Slots E 1) ∧ Time.Regular p.t (Slots E 2)) :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
    letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
    letI : ∀ s, Algebra B (E s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
    ∃ cut : Time.MarkedSpecialization (Γ := End T) (Δ := End T') p, ∀ x,
      nativeActualCechOriginalAugmentation T' V aY (cut.red x) =
        C.actualTimeCutZeroAlgHom P (nativeActualCechOriginalAugmentation T U aX x) := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
  letI : ∀ s, Algebra B (E s) := fun s => nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
  letI : ∀ s, Module B (E s) := fun s =>
    (nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T).toModule
  letI : ∀ s, Algebra A (F s) := fun s => nativeActualEndOnOpenBaseAlgebra aY (nativeAtlasFiniteIntersection V s) T'
  letI : ∀ s, Algebra B (F s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra (aY.comp (algebraMap B A)) (nativeAtlasFiniteIntersection V s) T'
  letI : ∀ s, Module B (F s) := fun s =>
    nativeActualEndOnOpenBaseModule (aY.comp (algebraMap B A)) (nativeAtlasFiniteIntersection V s) T'
  let i := nativeActualCechOriginalAugmentation T U aX
  let inc := nativeActualCechOriginalAugmentation T' V aY
  let d₀ := delta (P.nonemptyRestrictions aX).asStrict.edges 0
  let d₁ := delta (P.nonemptyRestrictions aX).asStrict.edges 1
  let d' := delta (Q.nonemptyRestrictions (aY.comp (algebraMap B A))).asStrict.edges 0
  have h := NativeActualCechLocalizedFaces.actualTargetAugmentation_exact_zero (B := B) Q aY cover overlap
  have image (y : Slots F 0) : y ∈ inc.range ↔ d' y = 0 := (h.2 y).symm
  have scalar (b : B) : algebraMap B (Slots F 0) b = algebraMap A (Slots F 0) (p.q b) := by
    rw [← DFunLike.congr_fun hp b]
    rfl
  exact Time.actualMarkedSpecialization_fromSameCechEqualizer p i d₀ d₁
    (C.actualTimeCutZeroAlgHom P) (C.actualTimeCutCechEquiv P p hp 0) (C.actualTimeCutCechEquiv P p hp 1) d' inc
    (fun x => (C.actualTimeCutCechEquiv_reads_zero_ring P p hp x).trans (C.actualTimeCutZeroAlgHom_read P x).symm)
    (C.actualTimeCutCechEquiv_signed P Q p hp 0)
    oldAug.inject oldAug.zero oldAug.one regular.1 regular.2 h.1 image scalar

#print axioms actualTimeCutMarkedSpecialization
end HigherReconstruction.D5ActualAffine.NativeActualCechPullbackData
end
