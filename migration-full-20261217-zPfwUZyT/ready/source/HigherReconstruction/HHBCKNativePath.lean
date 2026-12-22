import HigherReconstruction.HHBCKNativeLabels
import HigherReconstruction.HHBCKAbove
import HigherReconstruction.HHCOSPathDetermination

/-! A marked zigzag of the actual dg cuts plus matching native derived
Ext matrices determines the marked quasi-isomorphism class. The sole
external rectification input is the stated COS envelope. -/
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
  (above : Intrinsic.LocalizedAbove P₁ d) (above' : Intrinsic.LocalizedAbove P₂ d)
  (roots : Block.RootCondition k)
  (Z : Type u) [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] [IsLocalRing Z]
  [IsAdicComplete (IsLocalRing.maximalIdeal Z) Z]
  (residue : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z)))
  (p : Zigzag (truncated P₁ (2-d)) (truncated P₂ (2-d)))


include qi qi' m n d hd coords coords' fg fg' roots above above' residue in
theorem native_path (read : Reads φ (dgCutoff d hd) p)
    (cos : HasEnvelope M m) :
    let h₁ := HHSemi.presents_minimal P₁ t (Cut.minUnary m) qi coords
    let h₂ := HHSemi.presents_minimal P₂ s (Cut.minUnary n) qi' coords'
    (∃ a, Represents t s qi qi' m n d hd p a) ∧
    (∀ a, Represents t s qi qi' m n d hd p a →
      (Extension φ m n (suspendedCutoff d hd) a ↔ NativeMatches φ P₁ P₂ d)) ∧
    (NativeMatches φ P₁ P₂ d ↔ heads φ h₁ h₂ (1-d)) ∧
    (NativeMatches φ P₁ P₂ d ↔ layers φ h₁ h₂ (1-d)) ∧
    (NativeMatches φ P₁ P₂ d ↔ Nonempty (Span φ P₁ P₂)) ∧
    (NativeMatches φ P₁ P₂ d ↔ Over φ P₁ P₂) := by
  intro h₁ h₂
  have cmp := nativeMatches_iff φ P₁ P₂ d
  obtain ⟨rep,each,head,layer,span,over⟩ := path_determination φ t s qi qi' m n d hd
    coords coords' fg fg' ((Intrinsic.localizedAbove_iff P₁ d).mp above)
    ((Intrinsic.localizedAbove_iff P₂ d).mp above') roots Z residue p read cos
  exact ⟨rep,fun a h => (each a h).trans cmp.symm,cmp.trans head,cmp.trans layer,
    cmp.trans span,cmp.trans over⟩

include qi qi' m n d hd coords coords' fg fg' roots above above' residue in
theorem native_over_iff_cut (cos : HasEnvelope M m) :
    Over φ P₁ P₂ ↔ CutOver φ P₁ P₂ (dgCutoff d hd) ∧ NativeMatches φ P₁ P₂ d :=
  (over_iff_cut φ t s qi qi' m n d hd coords coords' fg fg'
    ((Intrinsic.localizedAbove_iff P₁ d).mp above) ((Intrinsic.localizedAbove_iff P₂ d).mp above')
    roots Z residue cos).trans (and_congr_right fun _ => (nativeMatches_iff φ P₁ P₂ d).symm)


section Three

variable (high : Intrinsic.LocalizedAbove P₁ 3) (high' : Intrinsic.LocalizedAbove P₂ 3)
  (delta : NativeDelta P₁ 3) (delta' : NativeDelta P₂ 3)
  (cos : HasEnvelope M m)

include qi qi' m n coords coords' fg fg' roots high high' residue delta delta' cos

/-- In the threefold situation the equality of the two Ext matrices is
forced by the literal Kronecker formulas on the two sides. The map of
degree zero is kept fixed, even if the two rings differ. -/
theorem native_first :
    Over φ P₁ P₂ ↔ CutOver φ P₁ P₂ (show (-1:ℤ) ≤ 0 by decide) :=
  (native_over_iff_cut φ t s qi qi' m n 3 (by decide) coords coords' fg fg'
    high high' roots Z residue cos).trans (and_iff_left (native_matches_delta φ P₁ P₂ delta delta'))

/-- The unmarked corollary does not posit an algebra marking for the
first sections. It is extracted from their actual quasi-isomorphism zigzag. -/
theorem native_any_first :
    Nonempty (Zigzag (side P₁) (side P₂)) ↔
    Nonempty (Zigzag (truncated P₁ (-1)) (truncated P₂ (-1))) := by
  constructor
  · rintro ⟨w⟩
    exact ⟨w.cut (-1)⟩
  · rintro ⟨w⟩
    obtain ⟨ψ,r,_⟩ := label_exists_unique t s qi qi' m n 3 (by decide) coords coords'
      (P₁:=P₁) (P₂:=P₂) w
    obtain ⟨q,_⟩ := (native_first ψ t s qi qi' m n coords coords' fg fg'
      roots Z residue high high' delta delta' cos).mpr ⟨w,r⟩
    exact ⟨q⟩

#print axioms native_first
#print axioms native_any_first
end Three

#print axioms native_path
#print axioms native_over_iff_cut
end HigherReconstruction.HHPrimitive.COS
