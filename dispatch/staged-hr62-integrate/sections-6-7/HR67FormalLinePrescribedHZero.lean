import HigherReconstruction.HR67FormalLinePrescribedRight
import HigherReconstruction.HR67KYOriginalWordsHZero

/-! # The prescribed H⁰ map in the literal formal-line case

Use the actual source and target completed Ginzburg models, not a
separately chosen zero model. The one forward arrow uses the same
substitution and cyclic witness obtained from the formal-line lift. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi.Single

open HigherReconstruction.Moser
open Ordinary Chain Weights
open scoped Classical

variable {k J K : Type} [Field k] [CharZero k] [Fintype J] [Fintype K]
    {W : Series k J} {V : Series k K}

/-- For the formal-line Jacobi algebra, the ordinary dg edge between
these original models induces the specified Jacobi isomorphism.
The original two alphabets and the actual choice of substitution
are retained. -/
theorem formalLine_prescribedHZero
    (G : Gamma (bouquet J) W) (H : Gamma (bouquet K) V)
    (line : JacRing W ≃ₐ[k] Line k)
    (φ : JacRing W ≃ₐ[k] JacRing V) :
    ∃ (F : Free k J ≃ₐ[k] Free k K)
        (hc : CyEq (F (Chain.potential G.normal)) (Chain.potential H.normal)),
      (∀ x, πFree V (F x) = φ (πFree W x)) ∧
      (∀ x, augFree k K (F x) = augFree k J x) ∧
      (∀ n x, Van n (F x) ↔ Van n x) ∧
      ((h0 G).symm.trans
        (Coh.along (DG.Zigzag.fwd (DG.Zigzag.nil G.dg) (KY.iso G H F hc).arrow))).trans
          (h0 H) = φ := by
  obtain ⟨F, read, aug, order, hc⟩ := formalLine_prescribedRight G.normal H.normal line φ
  refine ⟨F, hc, read, aug, order, ?_⟩
  apply AlgEquiv.ext
  intro y
  obtain ⟨x, rfl⟩ := πFree_surjective W y
  change h0 H (Coh.arrow (KY.iso G H F hc).arrow ((h0 G).symm (πFree W x))) =
    φ (πFree W x)
  exact (KY.iso_h0_piFree G H F hc x).trans (read x)

#print axioms formalLine_prescribedHZero
end HigherReconstruction.PCDual.GZ.Jacobi.Single
end
