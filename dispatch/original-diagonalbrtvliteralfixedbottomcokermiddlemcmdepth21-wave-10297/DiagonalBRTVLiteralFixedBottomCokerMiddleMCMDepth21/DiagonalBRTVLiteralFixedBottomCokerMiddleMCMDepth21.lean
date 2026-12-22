import HigherReconstruction.DiagonalBRTVLiteralCokerSaturationExtension21
import HigherReconstruction.DiagonalBRTVActualAmbientPresentationOfDepth31
import HigherReconstruction.DiagonalBRTVActualEntryCokOfAmbientPresentation31
import HigherReconstruction.DiagonalBRTVLiteralEntryCokDepth31
import HigherReconstruction.DiagonalSelectedTwAllCM
import HigherReconstruction.GMSummand

/-! The same supplied bottom row has a finite MCM middle. We use the
retained-end ordinary Coker realization of this exact row to transport
depth to W itself. The auxiliary realizing factor neither replaces W
nor supplies a geometric distinguished-triangle structure. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita PointRecovery.Morita.Z2
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
local notation "CMObj" => _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Objects

variable {k I R : Type} [Field k] [Fintype I] [CommRing R] [IsLocalRing R] [Algebra k R]
    {F : P k I} (s : Fibre k R F)

set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalFixedBottomCokerMiddle_hasMCMDepth21
    (aAff : Affine F) {d : ℕ} (hcard : Fintype.card I = d+1)
    (hBase : Depth.AtLeast R R d) (T : Z2.Label F) (W : Coh R) (S' : CMObj R d)
    (bot : Slice R (s.entryCok T.down).M W.M S'.val.M) :
    Subsingleton W.M ∨ Depth.AtLeast R W.M d := by
  obtain ⟨Pres⟩ : Nonempty
      (_root_.HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.AmbientPresentationOfCoh31 s S'.val) := by
    have hs : Subsingleton S'.val.M ∨ Depth.AtLeast R S'.val.M d := S'.property
    rcases hs with h₀ | h₁
    · exact ambientPresentationOfZero31 s S'.val h₀
    · exact ambientPresentationOfDepth31 s aAff d hcard S'.val h₁
  obtain ⟨V,⟨eV⟩⟩ := actualEntryCokOfAmbientPresentation31 s S'.val Pres
  let tgtCok := s.entryCok T.down
  let r : Slice R tgtCok.M W.M S'.val.M := bot
  let eT : tgtCok.M ≃ₗ[R] tgtCok.M := LinearEquiv.refl R tgtCok.M
  obtain ⟨f,e,_,_⟩ :=
    literalCokerSliceRealizeRetainedEnds21 s aAff (A:=tgtCok) (W:=W) (B:=S'.val)
      (U:=T) (V:=V) r eT eV
  let Z : Z2.Label F := literalStandardConeOfClosed21 (algebraMap k (P k I)) f
  let eZ : (s.entryCok Z.down).M ≃ₗ[R] W.M := e
  have hs : Subsingleton (s.entryCok Z.down).M ∨ Depth.AtLeast R (s.entryCok Z.down).M d :=
    s.literalEntryCokDepth31 aAff Z.down d hBase
  rcases hs with h₀ | ⟨l,hl,hm,hr⟩
  · letI : Subsingleton (s.entryCok Z.down).M := h₀
    exact Or.inl ⟨fun x y => eZ.symm.injective (Subsingleton.elim _ _)⟩
  · by_cases hW : Subsingleton W.M
    · exact Or.inl hW
    · letI : Nontrivial W.M := not_subsingleton_iff_nontrivial.mp hW
      letI : Module.Finite R W.M := W.finite
      have hsplit : eZ.toLinearMap.comp eZ.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext eZ.apply_symm_apply
      have hweak : Depth.Weak W.M l :=
        Depth.Trace.retract eZ.symm.toLinearMap eZ.toLinearMap hsplit l hr.1
      exact Or.inr ⟨l,hl,hm,Depth.Trace.regular_of_weak hm hweak⟩

#print axioms literalFixedBottomCokerMiddle_hasMCMDepth21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
