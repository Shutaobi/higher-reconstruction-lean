import HROriginalKMRegularRingMapSemantics
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! Precisely typed external statements used for the verified
original completion comparison. These are propositions to be supplied
as hypotheses, not declared axioms or proved by this file. See the
original completion regularity application ledger. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalRegularitySemantics
open scoped TensorProduct

universe u

/-- Stacks 07PX, finite type over a complete Noetherian local ring. -/
def G_Ring_07PX : Prop :=
  ∀ (D A : Type u) [CommRing D] [CommRing A] [IsLocalRing D] (b : D →+* A),
    IsNoetherianRing D → IsAdicComplete (IsLocalRing.maximalIdeal D) D →
      b.FiniteType → G_Ring A

/-- Stacks 0AH2, with the stated codomain identification under an
isomorphism preserving the completion map. Regularity is invariant
under this codomain ring isomorphism. -/
def RegularCompletion_0AH2 : Prop :=
  ∀ (A L : Type u) [CommRing A] [CommRing L] (I : Ideal A) (f : A →+* L)
    (e : AdicCompletion I A ≃+* L),
      e.toRingHom.comp (algebraMap A (AdicCompletion I A)) = f →
        G_Ring A → RegularRingMap f

/-- Stacks 07C1: finite type base change, with the actual second leg. -/
def RegularBaseChange_07C1 : Prop :=
  ∀ (A L Q : Type u) [CommRing A] [CommRing L] [CommRing Q] (f : A →+* L) (q : A →+* Q),
    RegularRingMap f → q.FiniteType →
      letI : Algebra A L := f.toAlgebra
      letI : Algebra A Q := q.toAlgebra
      RegularRingMap ((Algebra.TensorProduct.includeRight : Q →ₐ[A] (L ⊗[A] Q)).toRingHom)

/-- Stacks 0H7S: regularity ascends along a regular map from a
regular ring when the target is Noetherian. -/
def RegularAscends_0H7S : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] (f : A →+* B),
    RegularRingMap f → IsNoetherianRing B → RegularRing A → RegularRing B

end HigherReconstruction.D5Contact.HROriginalRegularitySemantics
