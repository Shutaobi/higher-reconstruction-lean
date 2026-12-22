import HigherReconstruction.DiagonalBRTVNativeSecondDerivedNatShiftedStalk31
import HigherReconstruction.DiagonalBRTVNativeFreeCoverShiftToDepth31
import HigherReconstruction.DiagonalBRTVNativeMCMPositiveShiftCosyzygy31
import HigherReconstruction.DiagonalBRTVSecondDerivedMCMStalkCoverInternalAB31

/-! Assemble the actual MCM object cover on the same native second
localization. The supplied depth of the base gives a finite syzygy
path on the nonnegative shifted stalk; the very same original Fibre
then removes the remaining nonnegative shift. The depth of the base
is left explicit and is proved on a separate ring-theoretic branch. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian
open BoundedCoh SYStalk.StalkBounded SYStalk.OmegaCup31
open FiniteQuotient.Recognition.Periodic
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [IsLocalRing R] [Algebra k R]
variable {F : P k I}

theorem actualNativeSecondDerivedMCMStalkCover_of_baseDepth31 (s : Fibre k R F)
    (a : Affine F) (d : ℕ) (hcard : Fintype.card I = d+1)
    (hBase : Depth.AtLeast R R d) : SecondDerivedMCMStalkCover31 R d := by
  letI : IsNoetherianRing R := s.noetherian
  intro X
  obtain ⟨M,n,⟨e⟩⟩ := actualNativeSecondDerived_natShiftedStalk31 X
  obtain ⟨K,hK,⟨f⟩⟩ := actualNativeFreeCoverShiftToDepth31 d hBase M (n : ℤ)
  have hshift : (n : ℤ) + (d : ℤ) = ((n+d : ℕ) : ℤ) := by
    rw [Nat.cast_add]
  let G : ℤ → SecondDerived31 R :=
    fun j => (qPerf31 R).obj ((qAc R).obj (nativeShift31 (object K) j))
  let h : G ((n : ℤ) + (d : ℤ)) ≅ G ((n+d : ℕ) : ℤ) := eqToIso (congrArg G hshift)
  obtain ⟨N,hN,⟨g⟩⟩ := actualNativeMCMPositiveShiftCosyzygy31 s a d hcard hBase K hK (n+d)
  exact ⟨N,hN,⟨e ≪≫ f ≪≫ h ≪≫ g⟩⟩

#print axioms actualNativeSecondDerivedMCMStalkCover_of_baseDepth31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
