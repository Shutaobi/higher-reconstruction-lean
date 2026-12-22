import HigherReconstruction.HHCOSFirstOver
import HigherReconstruction.HHCOSCutSpan

/-!
# Arbitrary path of actual sections: necessary and sufficient fixed-label tests
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open scoped TensorProduct
open DGSide Rebase

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q] (φ : R ≃ₐ[k] S)
  {M : Model k A R} {N : Model k B S} {U : Model k J S}

variable {Q₁ J₁ : Type u} [Ring Q₁] [Algebra k Q₁] {U₁ : Model k J₁ R}
  {P₁ : DGSide U₁ Q₁} {P₂ : DGSide U Q}
  (t : Transition M U₁) (s : Transition N U)
  (qi : Function.Bijective (Unary.onH (M.d₁_unary U₁ t.amap)))
  (qi' : Function.Bijective (Unary.onH (N.d₁_unary U s.amap)))
  (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0)
  (d : ℤ) (hd : 2 ≤ d)
  (coords : Function.Bijective M.zeroCoordinates)
  (coords' : Function.Bijective N.zeroCoordinates)
  (fg : ∀ i : ℤ, i < 0 → Module.Finite R
    ((HHSemi.presents_minimal P₁ t (Cut.minUnary m) qi coords).Graded i))
  (fg' : ∀ i : ℤ, i < 0 → Module.Finite S
    ((HHSemi.presents_minimal P₂ s (Cut.minUnary n) qi' coords').Graded i))
  (above : Intrinsic.Above P₁ d) (above' : Intrinsic.Above P₂ d)
  (roots : Block.RootCondition k)
  (Z : Type u) [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] [IsLocalRing Z]
  [IsAdicComplete (IsLocalRing.maximalIdeal Z) Z]
  (residue : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z)))
  (p : Zigzag (truncated P₁ (2-d)) (truncated P₂ (2-d)))


theorem follows_reads (e : Follows φ d p) : Reads φ (dgCutoff d hd) p := by
  obtain ⟨X,g⟩ := e
  intro z
  rw [← g 0]
  exact (X.zigzag.cut_over (dgCutoff d hd) φ).mpr X.zigzag_commutes z

include qi qi' m n d hd coords coords' fg fg' roots above above' residue in
theorem follows_iff (cos : HasEnvelope M m) :
    Follows φ d p ↔ Reads φ (dgCutoff d hd) p ∧ Matches φ P₁ P₂ d := by
  constructor
  · intro e
    refine ⟨follows_reads φ d hd p e,?_⟩
    obtain ⟨X,_⟩ := e
    exact Over.matches φ t s qi qi' m n (IsLocalRing.maximalIdeal Z)
      (IsLocalRing.maximalIdeal_le_jacobson ⊥) residue X.over d
  · rintro ⟨r,b⟩
    obtain ⟨⟨a,g⟩,each,_⟩ := path_determination φ t s qi qi' m n d hd coords coords' fg fg'
      above above' roots Z residue p r cos
    exact strictify_cut φ t s qi qi' m n d hd coords coords' p a cos g ((each a g).mpr b)

section Three
variable (above₃ : Intrinsic.Above P₁ 3) (above₃' : Intrinsic.Above P₂ 3)
  (cos : HasEnvelope M m) (delta : TopDelta P₁ 3) (delta' : TopDelta P₂ 3)
  (p₁ : Zigzag (truncated P₁ (-1)) (truncated P₂ (-1)))

include qi qi' m n coords coords' fg fg' roots above₃ above₃' residue cos delta delta' in
theorem follows_first :
    Follows (P₁:=P₁) (P₂:=P₂) φ 3 p₁ ↔ Reads φ (show (-1:ℤ) ≤ 0 by decide) p₁ := by
  have e := follows_iff φ t s qi qi' m n 3 (by decide) coords coords' fg fg' above₃ above₃'
    roots Z residue p₁ cos
  exact e.trans (and_iff_left (matches_delta φ P₁ P₂ delta delta'))

include qi qi' m n coords coords' fg fg' roots above₃ above₃' residue cos delta delta' in
theorem unique_first :
    ∃! ψ : R ≃ₐ[k] S, Follows (P₁:=P₁) (P₂:=P₂) ψ 3 p₁ := by
  have fixed (ψ : R ≃ₐ[k] S) := follows_first ψ t s qi qi' m n coords coords' fg fg'
    roots Z residue above₃ above₃' cos delta delta' p₁
  obtain ⟨ψ,r,u⟩ := label_exists_unique t s qi qi' m n 3 (by decide) coords coords'
    (P₁:=P₁) (P₂:=P₂) p₁
  exact ⟨ψ,(fixed ψ).mpr r,fun η h => u η ((fixed η).mp h)⟩

end Three

end HigherReconstruction.HHPrimitive.COS
