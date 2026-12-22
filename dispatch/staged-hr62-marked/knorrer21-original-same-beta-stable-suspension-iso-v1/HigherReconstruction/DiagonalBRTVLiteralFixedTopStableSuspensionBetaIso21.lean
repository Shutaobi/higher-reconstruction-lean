import HigherReconstruction.DiagonalBRTVActualOrdinaryStableCMCategory31
import HigherReconstruction.DiagonalBRTVLiteralStandardTakahashiSameCoker21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftStableQuotientClasses21

/-! The reverse quotient map beta in the fixed-row connector is the
stable suspension comparison, not an independently selected map.
Surjectivity of the same top quotient pins it to the inverse-modulo-
projectives theorem on the same v0, j_Q, and q_Q. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita PointRecovery.Morita.Z2
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
open _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM
local notation "CMObj" => _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Objects

variable {k I R : Type} [Field k] [Fintype I] [CommRing R] [IsLocalRing R] [Algebra k R]
    {F : P k I} (s : Fibre k R F) (Q : Z2.Label F) (aAff : Affine F)
variable {d : ℕ} (J' : Coh R) (S' : CMObj R d)
variable (top : Slice R (s.entryCok Q.down).M J'.M S'.val.M)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalFixedTopStableSuspensionBetaIso21 [Module.Projective R J'.M]
    (hBase : Depth.AtLeast R R d)
    (v₀ : J'.M →ₗ[R] (s.literalShiftFreeCoh31 Q.down).M)
    (hv : ∀ x, v₀ (top.i x) = literalShiftInclR31 s Q.down x)
    (β : S'.val.M →ₗ[R] (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M)
    (hβ : ∀ z, β (top.p z) = literalSignedShiftQuotientR21 s Q.down (v₀ z)) :
    let S := literalEntryCokerStableCMObject21 k s aAff d hBase
      (ULift.up (Factor.literalSuspendFactor31 Q.down))
    letI := actualOrdinaryStableCMCategory31 R d
    ∃ (u₀ : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] J'.M)
        (α : S.val.M →ₗ[R] S'.val.M) (e : S' ≅ S),
      (∀ x, u₀ (literalShiftInclR31 s Q.down x) = top.i x) ∧
      (∀ z, α (literalSignedShiftQuotientR21 s Q.down z) = top.p (u₀ z)) ∧
      e.hom = actualOrdinaryStableCMClass31 R d (U:=S') (V:=S) β ∧
      e.inv = actualOrdinaryStableCMClass31 R d (U:=S) (V:=S') α := by
  let S := literalEntryCokerStableCMObject21 k s aAff d hBase
    (ULift.up (Factor.literalSuspendFactor31 Q.down))
  letI := actualOrdinaryStableCMCategory31 R d
  obtain ⟨u₀,α,β₀,hu,hα,hβ₀,hS,hS'⟩ :=
    literalSignedShift_quotientComparisons_stableClass21 s Q aAff J' S'.val top v₀ hv
  have he : β₀ = β := LinearMap.ext fun y => by
    obtain ⟨z,hz⟩ := top.onto y
    calc
      β₀ y = β₀ (top.p z) := congrArg (fun x : S'.val.M => β₀ x) hz.symm
      _ = β (top.p z) := (hβ₀ z).trans (hβ z).symm
      _ = β y := congrArg (fun x : S'.val.M => β x) hz
  subst β₀
  let f : S' ⟶ S := actualOrdinaryStableCMClass31 R d (U:=S') (V:=S) β
  let g : S ⟶ S' := actualOrdinaryStableCMClass31 R d (U:=S) (V:=S') α
  let e : S' ≅ S := {
    hom := f
    inv := g
    hom_inv_id := by
      calc
        f ≫ g = actualOrdinaryStableCMClass31 R d (U:=S') (V:=S') (α.comp β) :=
          actualOrdinaryStableCMClass_comp31 R d (U:=S') (V:=S) (W:=S') β α
        _ = 𝟙 S' := hS'
    inv_hom_id := by
      calc
        g ≫ f = actualOrdinaryStableCMClass31 R d (U:=S) (V:=S) (β.comp α) :=
          actualOrdinaryStableCMClass_comp31 R d (U:=S) (V:=S') (W:=S) α β
        _ = 𝟙 S := hS }
  exact ⟨u₀,α,e,hu,hα,rfl,rfl⟩

#print axioms literalFixedTopStableSuspensionBetaIso21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
