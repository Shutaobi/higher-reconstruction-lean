import HigherReconstruction.HHCOSTaggedCut

/-!
# The arbitrary-d extension on actual labelled dg algebras and actual windows

No full quasi-isomorphism, coefficient inverse, tower, or comparison of
linear labels at the cut is assumed. The map at the cut is given as a
zigzag; the comparison below retains its map in every retained degree.
It does NOT assert equality in a localization of dg categories.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.HHBarMap HigherReconstruction.HHArityCone Rebase
universe u
variable {k R S Q Q' J J' : Type u} [Field k]
  [Ring R] [Algebra k R] [Ring S] [Algebra k S]
  [Ring Q] [Algebra k Q] [Ring Q'] [Algebra k Q']
  {U : Model k J R} {U' : Model k J' S}
  {P : DGSide U Q} {P' : DGSide U' Q'} {X Y : AlgebraDG k}

set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 275000

/-- Exactly the endpoint hypotheses on a single chosen dg algebra. -/
structure StageData (P : DGSide U Q) (d : ℤ) where
  A : Type u
  M : Model k A R
  t : Transition M U
  qi : Function.Bijective (Unary.onH (M.d₁_unary U t.amap))
  m : ∀ a, M.m [a] = 0
  coords : Function.Bijective M.zeroCoordinates
  fg : ∀ i : ℤ, i < 0 → Module.Finite R
    ((HHSemi.presents_minimal P t (Cut.minUnary m) qi coords).Graded i)
  above : Intrinsic.Above P d

namespace Tagged
variable {label : H X 0 → R} {label' : H Y 0 → S}
  (p : Tagged (X:=X) P label) (p' : Tagged (X:=Y) P' label')
  (φ : R ≃ₐ[k] S) (d : ℤ) (hd : 2 ≤ d)
  (a : StageData P d) (b : StageData P' d)
  (roots : Block.RootCondition k)
  (Z : Type u) [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] [IsLocalRing Z]
  [IsAdicComplete (IsLocalRing.maximalIdeal Z) Z]
  (residue : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z)))
  (cos : HasEnvelope a.M a.m)
  (f : Zigzag (X.window (2-d)) (Y.window (2-d)))

include p p' a b roots residue cos in
theorem lift_cut (hf : let hc : 2-d ≤ 0 := dgCutoff d hd
    ∀ z, windowLabel label' hc (f.equiv 0 z) = φ (windowLabel label hc z))
    (matrix : Matches φ P P' d) :
    ∃ q : Zigzag X Y, (∀ z, label' (q.equiv 0 z) = φ (label z)) ∧
      ∀ (i : ℤ) (l : 2-d ≤ i) (u : i ≤ 0) (x : H X i),
        f.equiv i (X.windowEquiv l u x) = Y.windowEquiv l u (q.equiv i x) := by
  have h := (follows_iff φ a.t b.t a.qi b.qi a.m b.m d hd a.coords b.coords a.fg b.fg
    a.above b.above roots Z residue (p.toCutAt p' f) cos).mpr
      ⟨p.toCutAt_reads p' φ (dgCutoff d hd) f hf,matrix⟩
  obtain ⟨s,ag⟩ := h
  refine ⟨move p.edge p'.edge s.zigzag,?_,p.toCutAt_maps p' f s.zigzag ag⟩
  exact move_zero p.edge p'.edge (r:=project P) (s:=project P') (r':=label) (s':=label')
    φ AlgEquiv.refl AlgEquiv.refl p.atZero p'.atZero s.zigzag s.zigzag_commutes

#print axioms lift_cut
end Tagged
end HigherReconstruction.HHPrimitive.COS

