import D5ActualSameOriginalCechSigned
import D5ActualCechZeroOriginalEntry

/-! The exact ordered Čech comparison between two genuine
pullbacks of the same original U gives the unique actual global
End comparison. This proves existence and both inverses in the
real zero kernels, not only equality of individual chart modules. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualSameOriginalCechComparison
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open NativeActualCechLocalizedFaces
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {V₁ V₂ : Y.Modules}
variable {B : Type u} [CommRing B] {m : ℕ} {W : Fin m → X.Opens} {L : Fin m → Y.Opens}
variable {η₁ : NativeActualRelativeSectionUnit g U V₁} {η₂ : NativeActualRelativeSectionUnit g U V₂}
variable (C : NativeActualSameOriginalCechComparison W L η₁ η₂)
variable (a : B →+* chartRing (⊤ : Y.Opens))
variable (P : NativeActualCechLocalizedFaces L V₁) (Q : NativeActualCechLocalizedFaces L V₂)
variable (cover : (⨆ j, L j) = ⊤)
variable (overlap₂ : ∀ s t : Intersection m 0,
  NativeOriginalAtlasOverlapData V₂ (nativeActualCechZeroOpen L s) (nativeActualCechZeroOpen L t))

include P Q cover overlap₂ in
theorem globalEnd_existsUnique (f : End V₁) :
    ∃! k : End V₂, originalEntry (U:=L) (T:=V₂) k =
      C.degreeLinear a 0 (originalEntry (U:=L) (T:=V₁) f) := by
  let x := originalEntry (U:=L) (T:=V₁) f
  let y := C.degreeLinear a 0 x
  have closeX : P.signedEndDelta a 0 x = 0 := P.originalEntry_closed a f
  have closeY : Q.signedEndDelta a 0 y = 0 := by
    change Q.signedEndDelta a 0 (C.degreeLinear a 0 x) = 0
    rw [C.degreeLinear_signed_commute a P Q 0 x, closeX, map_zero]
  obtain ⟨k, hk⟩ := (Q.originalEntry_exact a cover overlap₂ y).mp closeY
  exact ⟨k, hk, fun k' hk' => Q.originalEntry_injective a cover overlap₂ (hk'.trans hk.symm)⟩

def globalEnd (f : End V₁) : End V₂ :=
  (C.globalEnd_existsUnique a P Q cover overlap₂ f).exists.choose

theorem globalEnd_reads (f : End V₁) :
    originalEntry (U:=L) (T:=V₂) (C.globalEnd a P Q cover overlap₂ f) =
      C.degreeLinear a 0 (originalEntry (U:=L) (T:=V₁) f) :=
  (C.globalEnd_existsUnique a P Q cover overlap₂ f).exists.choose_spec

theorem globalEnd_reads_actualZeroSlot (f : End V₁) (s : Intersection m 0) :
    evalLinear (nativeActualCechZeroOpen L s) V₂ (C.globalEnd a P Q cover overlap₂ f) =
      C.slotLinear a s.val (Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0))
        (evalLinear (nativeActualCechZeroOpen L s) V₁ f) :=
  congrFun (C.globalEnd_reads a P Q cover overlap₂ f) s

theorem globalEnd_bijective
    (overlap₁ : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData V₁ (nativeActualCechZeroOpen L s) (nativeActualCechZeroOpen L t)) :
    Function.Bijective (C.globalEnd a P Q cover overlap₂) := by
  let e := C.degreeLinear a 0
  constructor
  · intro f f' h
    apply P.originalEntry_injective a cover overlap₁
    apply e.injective
    exact (C.globalEnd_reads a P Q cover overlap₂ f).symm.trans
      ((congrArg (originalEntry (U:=L) (T:=V₂)) h).trans
        (C.globalEnd_reads a P Q cover overlap₂ f'))
  · intro k
    let y := originalEntry (U:=L) (T:=V₂) k
    let x := e.symm y
    have closeY : Q.signedEndDelta a 0 y = 0 := Q.originalEntry_closed a k
    have closeX : P.signedEndDelta a 0 x = 0 := by
      apply (C.degreeLinear a 1).injective
      calc
        _ = Q.signedEndDelta a 0 (e x) := (C.degreeLinear_signed_commute a P Q 0 x).symm
        _ = 0 := by rw [show e x = y from e.apply_symm_apply y, closeY]
        _ = _ := (map_zero (C.degreeLinear a 1)).symm
    obtain ⟨f, hf⟩ := (P.originalEntry_exact a cover overlap₁ x).mp closeX
    refine ⟨f, Q.originalEntry_injective a cover overlap₂ ?_⟩
    exact (C.globalEnd_reads a P Q cover overlap₂ f).trans
      ((congrArg e hf).trans (e.apply_symm_apply y))

#print axioms globalEnd_existsUnique
#print axioms globalEnd_reads
#print axioms globalEnd_reads_actualZeroSlot
#print axioms globalEnd_bijective
end HigherReconstruction.D5ActualAffine.NativeActualSameOriginalCechComparison
end
