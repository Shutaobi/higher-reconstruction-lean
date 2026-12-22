import HigherReconstruction.DiagonalSection31CFOriginalARRTWNamedCodimInstall31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWOriginalCanonicalGraftRaw31

/-! Use the original strict corner sector for the actual derived raw
ordered doubled configuration and exact graft read. This removes
the imported raw premise at precisely the entrance of the existing
named codimension phase installer. The relative chart installation
and global orientation/Stokes are not asserted. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWOriginalCanonicalStrictRawOnSector31 {k : WithTop ℕ∞}
    (w₀ : CF31ARRTWEllipsoidProduct31 b n) (hw₀ : w₀ ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (C : Finset (Slot b n))
    (N : Set (Chart ℝ b n)) (hN : IsOpen N) (y₀ : Chart ℝ b n) (hy₀ : y₀ ∈ N)
    (a : Finset (CFDoubleLabels31 b n) → CF31ARRTWGraftCoordinate31 b n)
    (smooth : ∀ T ∈ cf31ARRTWCanonicalNestedFamily31 w₀, ContDiffOn ℝ k (a T).1 N ∧ ContDiffOn ℝ k (a T).2 N)
    (means : ∀ (B : CF31ARRTWRetainedSubset31 b n) (_ : B.val ∈ cf31ARRTWCanonicalNestedFamily31 w₀)
      S (hS : S ∈ cf31ARRTWOriginalChildren31 (cf31ARRTWCanonicalNestedFamily31 w₀) B.val),
      (a S).1 y₀ = cf31ARRTWChildCenterIn31 B S
        (cf31ARRTWOriginalChildren_proper31 _ _ _ hS).2.1 w₀)
    (active : ∀ T ∈ cf31ARRTWCanonicalNestedFamily31 w₀, 1 < T.card →
      T ≠ Finset.univ → (a T).2 y₀ = 0)
    (mirror : ∀ y ∈ N, ∀ S ∈ cf31ARRTWCanonicalNestedFamily31 w₀,
      (a (S.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding)).1 y = bar ((a S).1 y) ∧
      (a (S.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding)).2 y = (a S).2 y)
    (positive : ∀ y : CF31ARRTWOriginalStrict31 C N, ∀ T ∈ cf31ARRTWCanonicalNestedFamily31 w₀,
      0 < (a T).2 y.val.val) :
    ∃ (O : Set (Chart ℝ b n)) (_ : O ⊆ N), IsOpen O ∧ y₀ ∈ O ∧
      ∃ raw : CF31ARRTWOriginalStrict31 C O → CF31ARRTWOriginalOpenDouble31 b n,
        ∀ y i, (raw y).val i = cf31GraftPath
          (((cf31ARRTWOriginalLeafPath31 (cf31ARRTWCanonicalNestedFamily31 w₀) i).map a).map
            (fun q => (q.1 y.val.val,q.2 y.val.val))) 0 := by
  classical
  obtain ⟨O,hO,hyO,hON,h⟩ :=
    cf31ARRTWOriginalCanonicalGraftRaw_exists31 w₀ hw₀ N hN y₀ hy₀ a smooth means active mirror
  let hx (y : CF31ARRTWOriginalStrict31 C O) := h y.val.val y.val.property.1
    (positive (cf31ARRTWOriginalStrictRestrict31 C hON y))
  refine ⟨O,hON,hO,hyO,fun y => Classical.choose (hx y),?_⟩
  intro y i
  exact congrFun (Classical.choose_spec (hx y)) i

#print axioms cf31ARRTWOriginalCanonicalStrictRawOnSector31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
