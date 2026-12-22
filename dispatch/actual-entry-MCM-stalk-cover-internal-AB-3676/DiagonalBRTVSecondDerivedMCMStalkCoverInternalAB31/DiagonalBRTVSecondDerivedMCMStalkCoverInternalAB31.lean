import HigherReconstruction.DiagonalBRTVActualAmbientPresentationOfDepth31
import HigherReconstruction.DiagonalBRTVActualSYPresentedStalkCoverViaSameCW9331

/-! The named Buchweitz density clause needs only an actual coherent
MCM stalk, not a finite projective ambient presentation as additional
data. Build the latter using the frozen internal ab/one_step proof
and the actual chart quotient π. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh BoundedQuotient
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4700
variable [IsLocalRing R]

def SecondDerivedMCMStalkCover31 (R : Type u) [CommRing R] [IsLocalRing R] (d : ℕ) : Prop :=
  ∀ X : SecondDerived31 R,
    ∃ C : Coh R,
      (Subsingleton C.M ∨ FiniteQuotient.Recognition.Periodic.Depth.AtLeast R C.M d) ∧
        Nonempty (X ≅ ((qAc R) ⋙ qPerf31 R).obj (StalkBounded.object C))

theorem secondDerivedPresentedStalkCover_of_mcmDepth31 (a : Affine F)
    (d : ℕ) (hcard : Fintype.card I = d+1)
    (cover : SecondDerivedMCMStalkCover31 R d) :
    SecondDerivedPresentedStalkCover31 k s := by
  intro X
  obtain ⟨C,hs,h⟩ := cover X
  obtain ⟨T⟩ : Nonempty (s.AmbientPresentationOfCoh31 C) := by
    rcases hs with h0 | hm
    · exact s.ambientPresentationOfZero31 C h0
    · exact s.ambientPresentationOfDepth31 a d hcard C hm
  exact ⟨C,T,h⟩

#print axioms SecondDerivedMCMStalkCover31
#print axioms secondDerivedPresentedStalkCover_of_mcmDepth31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
