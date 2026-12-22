import HigherReconstruction.PeifferBoothFullEvalCarrier31

/-! The strict extension on the same full derived quotient. Its two
generator equations determine this very map, not just its cohomology.
No quasi-isomorphism or relative quotient applicability is asserted. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined

open HHPrimitive.COS HHBarMap.DGSide
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) (D : AlgebraDG k) (a : Λ →ₐ[k] D.T) (h : D.T)
  (eh : a W.e * h = h) (he : h * a W.e = h)
  (a0 : ∀ x, a x ∈ D.W 0) (ad : ∀ x, D.d (a x) = 0)
  (h1 : h ∈ D.W (-1)) (hd : D.d h = a W.e)

def boothFullEvalStrict31 : StrictDG (full W).W (full W).d D.W D.d where
  alg := W.eval a h eh he
  grade := boothFullEval_grade31 W D a h eh he a0 h1
  chain x := (boothFullEval_all_d31 W D a h eh he a0 ad h1 hd x).symm

#print axioms boothFullEvalStrict31
end HigherReconstruction.PeifferBar.Adjoined
