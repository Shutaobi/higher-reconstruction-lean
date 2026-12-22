import HigherReconstruction.HHCOSWindowPresentation

/-! # D13 at a non-coordinate dg algebra carrying a specified H⁰ labelling -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.HHBarMap
universe u
variable {k R S Q Q' J J' : Type u} [Field k]
  [Ring R] [Algebra k R] [Ring S] [Algebra k S]
  [Ring Q] [Algebra k Q] [Ring Q'] [Algebra k Q']
  {U : Model k J R} {U' : Model k J' S}
  {P : DGSide U Q} {P' : DGSide U' Q'} {X Y : AlgebraDG k}

open HigherReconstruction.HHArityCone Rebase

/-- Exactly the minimal transfer, negative finiteness and simple Ext bounds of
the d=3 stage theorem. This bundles no comparison data between two objects. -/
structure ThreeData (P : DGSide U Q) where
  A : Type u
  M : Model k A R
  t : Transition M U
  qi : Function.Bijective (Unary.onH (M.d₁_unary U t.amap))
  m : ∀ a, M.m [a] = 0
  coords : Function.Bijective M.zeroCoordinates
  fg : ∀ i : ℤ, i < 0 → Module.Finite R
    ((HHSemi.presents_minimal P t (Cut.minUnary m) qi coords).Graded i)
  above : Intrinsic.Above P 3
  delta : TopDelta P 3

namespace Tagged
variable {label : H X 0 → R} {label' : H Y 0 → S}
  (p : Tagged (X:=X) P label) (p' : Tagged (X:=Y) P' label')
  (φ : R ≃ₐ[k] S)
  {read : H (X.window (-1)) 0 → R} {read' : H (Y.window (-1)) 0 → S}
  (comm : ∀ z, read (X.windowEquiv (by decide : (-1:ℤ) ≤ 0) le_rfl z) = label z)
  (comm' : ∀ z, read' (Y.windowEquiv (by decide : (-1:ℤ) ≤ 0) le_rfl z) = label' z)
  (a : ThreeData P) (b : ThreeData P')
  (roots : Block.RootCondition k)
  (Z : Type u) [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] [IsLocalRing Z]
  [IsAdicComplete (IsLocalRing.maximalIdeal Z) Z]
  (residue : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z)))
  (cos : HasEnvelope a.M a.m)

include p p' comm comm' a b roots residue cos in
theorem three :
    (∃ f : Zigzag X Y, ∀ z, label' (f.equiv 0 z) = φ (label z)) ↔
      ∃ f : Zigzag (X.window (-1)) (Y.window (-1)), ∀ z, read' (f.equiv 0 z) = φ (read z) :=
  (p.over p' φ).symm.trans
    ((over_first φ a.t b.t a.qi b.qi a.m b.m a.coords b.coords a.fg b.fg a.above b.above
      roots Z residue cos a.delta b.delta).trans (p.cut p' φ comm comm'))

#print axioms three
end Tagged
end HigherReconstruction.HHPrimitive.COS

