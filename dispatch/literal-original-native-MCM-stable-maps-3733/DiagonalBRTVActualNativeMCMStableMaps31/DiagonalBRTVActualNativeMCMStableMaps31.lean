import HigherReconstruction.DiagonalBRTVLiteralEntryCokDepth31
import HigherReconstruction.DiagonalBRTVActualSYEntryCokStableMapsViaNativeSecondOneWay31

/-! The remaining named stable-map statement lives on actual finite
MCM coherent stalks in the same native second quotient. Applicability
to every literal cokernel follows from its internally proved depth;
the statement does not itself quantify arbitrary old singular models. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh BoundedQuotient
open FiniteQuotient.Recognition.Periodic
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4700

/-- Buchweitz's map clause in the actual native Verdier quotient, for
the stock regular-sequence description of MCM or the zero module. -/
structure SecondDerivedMCMStableMaps31 (R : Type u) [CommRing R] [IsLocalRing R]
    (d : ℕ) : Prop where
  onto {C D : Coh R} (hc : Subsingleton C.M ∨ Depth.AtLeast R C.M d)
      (hd : Subsingleton D.M ∨ Depth.AtLeast R D.M d) :
    Function.Surjective ((nativeSecondCoherentProjection31 R).map
      (X:=⟨C⟩) (Y:=⟨D⟩))
  kernel {C D : Coh R} (hc : Subsingleton C.M ∨ Depth.AtLeast R C.M d)
      (hd : Subsingleton D.M ∨ Depth.AtLeast R D.M d)
      (f g : C.M →ₗ[R] D.M) :
    (nativeSecondCoherentProjection31 R).map (X:=⟨C⟩) (Y:=⟨D⟩) f =
      (nativeSecondCoherentProjection31 R).map (X:=⟨C⟩) (Y:=⟨D⟩) g →
      ∃ T : Coh R, Module.Projective R T.M ∧ ∃ (α : C.M →ₗ[R] T.M)
        (β : T.M →ₗ[R] D.M), f - g = β.comp α

theorem secondDerivedEntryCokStableMapsOneWay_of_mcmDepth31 (a : Affine F)
    (d : ℕ) (base : Depth.AtLeast R R d)
    (l : SecondDerivedMCMStableMaps31 R d) : SecondDerivedEntryCokStableMapsOneWay31 k s where
  onto Q T := l.onto (s.literalEntryCokDepth31 a Q.down d base) (s.literalEntryCokDepth31 a T.down d base)
  kernel Q T := l.kernel (s.literalEntryCokDepth31 a Q.down d base) (s.literalEntryCokDepth31 a T.down d base)

#print axioms SecondDerivedMCMStableMaps31
#print axioms secondDerivedEntryCokStableMapsOneWay_of_mcmDepth31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
