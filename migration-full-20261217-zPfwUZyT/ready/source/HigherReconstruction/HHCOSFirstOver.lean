import HigherReconstruction.HHCOSPathDetermination

/-!
# The three-dimensional Kronecker case, retaining the prescribed coefficient map

No choice of minimal arrow is assumed. Both sides quantify over genuine
zigzags of dg quasi-isomorphisms; on the right the only sections are the
two good quotients by the components below −1 and their boundaries.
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
  (above : Intrinsic.Above P₁ 3) (above' : Intrinsic.Above P₂ 3)
  (roots : Block.RootCondition k)
  (Z : Type u) [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] [IsLocalRing Z]
  [IsAdicComplete (IsLocalRing.maximalIdeal Z) Z]
  (residue : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z)))
  (cos : HasEnvelope M m) (delta : TopDelta P₁ 3) (delta' : TopDelta P₂ 3)

include qi qi' m n coords coords' fg fg' roots above above' residue cos delta delta' in
theorem over_first :
    Over φ P₁ P₂ ↔ CutOver φ P₁ P₂ (show (-1:ℤ) ≤ 0 by decide) := by
  have h := over_iff_cut φ t s qi qi' m n 3 (by decide) coords coords' fg fg'
    above above' roots Z residue cos
  exact h.trans (and_iff_left (matches_delta φ P₁ P₂ delta delta'))

include qi qi' m n coords coords' fg fg' roots above above' residue cos delta delta' in
theorem any_first :
    Nonempty (Zigzag (side P₁) (side P₂)) ↔
    Nonempty (Zigzag (truncated P₁ (-1)) (truncated P₂ (-1))) := by
  constructor
  · rintro ⟨p⟩
    exact ⟨p.cut (-1)⟩
  · rintro ⟨p⟩
    obtain ⟨ψ,r,_⟩ := label_exists_unique t s qi qi' m n 3 (by decide) coords coords'
      (P₁:=P₁) (P₂:=P₂) p
    obtain ⟨q,_⟩ := (over_first ψ t s qi qi' m n coords coords' fg fg' above above'
      roots Z residue cos delta delta').mpr ⟨p,r⟩
    exact ⟨q⟩

end HigherReconstruction.HHPrimitive.COS
