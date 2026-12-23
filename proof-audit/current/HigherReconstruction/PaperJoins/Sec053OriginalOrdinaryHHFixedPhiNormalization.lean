import HigherReconstruction.PeifferOrbitMarked

/-! Exact robustness statement for the ordinary HH³ test in Theorem 5.3.
The second lift lies over the identical ordinary algebra map. No pointwise
identification of its coefficient normalization with the chart lift is required.
This does not construct the canonical local-cohomology lift. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Parameter
open HigherReconstruction.FixedPhi
open HigherReconstruction.FixedPhi.Ordinary
universe u
variable {k A B R S : Type u} [Field k] [Ring A] [Ring B] [Ring R] [Ring S]
  [Algebra k A] [Algebra k B] [Algebra k R] [Algebra k S]
  [Algebra (O k) R] [Algebra (O k) S]
  [IsScalarTower k (O k) R] [IsScalarTower k (O k) S]
  [IsLocalRing (O k)] [IsNoetherianRing (O k)]
  (F : Parameter k A R) (G : Parameter k B S) (φ : A ≃ₐ[k] B)

/-- Independent normalization changes neither side of the ordinary cyclic-line test.
The target endomorphism ring and semilocality are supplied by its actual dual frame. -/
theorem originalOrdinaryPhiTestIndependent53
    (s : Change F.actions G.actions φ) (x : F.actions.cycles) (y : G.actions.cycles) :
    (Ordinary.transportEquiv s 3 '' F.canonicalCyclic x = G.canonicalCyclic y) ↔
      (F.phiStar G φ 3 '' F.canonicalCyclic x = G.canonicalCyclic y) := by
  letI : Finite (MaximalSpectrum (Subring.center S)) :=
    PeifferBar.SemiLocal.dual (O k) G.dualFrame
  have scal : EndScalars G.actions := G.dualFrame.endScalars
  exact (Ordinary.three_orbit s x y).trans <|
    (first_criterion scal s x y).symm.trans <|
    (first_criterion scal (F.intrinsic G φ).change x y).trans
      (F.phiStar_orbit G φ x y).symm

#print axioms originalOrdinaryPhiTestIndependent53
end HigherReconstruction.ResidueDual.Parameter
end
