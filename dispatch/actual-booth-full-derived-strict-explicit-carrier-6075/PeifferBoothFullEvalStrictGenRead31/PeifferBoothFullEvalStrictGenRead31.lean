import HigherReconstruction.PeifferBoothFullEvalStrict31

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

theorem boothFullEvalStrict_coeff31 (x : Λ) :
    (boothFullEvalStrict31 W D a h eh he a0 ad h1 hd).alg (W.i x) = a x :=
  W.eval_i a h eh he x

theorem boothFullEvalStrict_h31 :
    (boothFullEvalStrict31 W D a h eh he a0 ad h1 hd).alg W.hc = h :=
  W.eval_hc a h eh he

theorem boothFullEvalStrict_same31
    (g : StrictDG (full W).W (full W).d D.W D.d)
    (gc : ∀ x, g.alg (W.i x) = a x) (gh : g.alg W.hc = h) :
    g = boothFullEvalStrict31 W D a h eh he a0 ad h1 hd := by
  apply StrictDG.ext
  have e : g.alg = (boothFullEvalStrict31 W D a h eh he a0 ad h1 hd).alg :=
    W.hom_ext
      (fun x => (gc x).trans (boothFullEvalStrict_coeff31 W D a h eh he a0 ad h1 hd x).symm)
      (gh.trans (boothFullEvalStrict_h31 W D a h eh he a0 ad h1 hd).symm)
  exact DFunLike.congr_fun e

#print axioms boothFullEvalStrict_coeff31
#print axioms boothFullEvalStrict_h31
#print axioms boothFullEvalStrict_same31
end HigherReconstruction.PeifferBar.Adjoined
