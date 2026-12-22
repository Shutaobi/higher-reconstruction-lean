import HigherReconstruction.SCZero

/-! # The formal-line case keeps the literal Jacobi isomorphism

The general homogeneous Jacobian-ideal proof has a second
transporter, which can change the specified algebra map. For a
minimal model of the formal line, both potentials already vanish.
The first marked substitution is therefore already a right
equivalence. This records its ordinary quotient map without
asserting a marked comparison of unrelated dg enhancements. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi.Single

open HigherReconstruction.Moser
open Chain Weights
open scoped Classical

variable {k J K : Type} [Field k] [CharZero k] [Fintype J] [Fintype K]
    {W : Series k J} {V : Series k K}

/-- Retain the very first lift of the supplied φ between these two
literal minimal Jacobi quotients. In this special case there is no
need to adjust it by a second ideal-preserving automorphism. -/
theorem formalLine_prescribedRight
    (h : Normal (bouquet J) W) (g : Normal (bouquet K) V)
    (line : JacRing W ≃ₐ[k] Line k)
    (φ : JacRing W ≃ₐ[k] JacRing V) :
    ∃ F : Free k J ≃ₐ[k] Free k K,
      (∀ x, πFree V (F x) = φ (πFree W x)) ∧
      (∀ x, augFree k K (F x) = augFree k J x) ∧
      (∀ n x, Van n (F x) ↔ Van n x) ∧
      CyEq (F (potential h)) (potential g) := by
  obtain ⟨_, hzero⟩ := line_unique h line
  obtain ⟨_, gzero⟩ := line_unique g (φ.symm.trans line)
  obtain ⟨F, read, order, _⟩ := jac_lift h g φ
  refine ⟨F, read, augmented F, order, ?_⟩
  have hW : potential h = 0 := Subtype.ext hzero
  have hV : potential g = 0 := Subtype.ext gzero
  rw [hW, hV, map_zero]
  intro n
  refine ⟨0, Submodule.zero_mem _, ?_⟩
  intro word _
  rw [sub_self]

#print axioms formalLine_prescribedRight
end HigherReconstruction.PCDual.GZ.Jacobi.Single
end
