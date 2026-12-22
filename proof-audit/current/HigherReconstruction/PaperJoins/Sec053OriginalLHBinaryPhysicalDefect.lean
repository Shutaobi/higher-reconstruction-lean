import HigherReconstruction.PaperJoins.Sec051OriginalPeifferLHTransfer

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
open BarTriangular BarCoderivation BarVariation BarMarked HHBarMap HHBarMap.DGSide HHArityCone HHPrimitive
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] (W : HAdjoin.Data k Λ)

/-- Only an algebra map. It is not a dg map to Λ concentrated in degree zero. -/
def originalEvenRead53 : W.Q →ₐ[k] Λ :=
  W.eval (AlgHom.id k Λ) 0 (mul_zero _) (zero_mul _)

private theorem evenRead_cut (a : W.cutModel.even) :
    originalEvenRead53 W a.val = W.toWords.even a := by
  have e : W.i (W.toWords.even a) = a.val :=
    congrArg (fun x : W.cutModel.even => x.val) (W.fromTo_even a)
  exact (congrArg (originalEvenRead53 W) e.symm).trans
    (W.eval_i (AlgHom.id k Λ) 0 (mul_zero _) (zero_mul _) (W.toWords.even a))

private theorem read_raw_boundary (y : W.cutModel.odd) :
    W.words.bd (W.words.π (W.out1 y.val)) = originalEvenRead53 W ((full W).d y.val) := by
  calc
    _ = W.words.bd (W.cutBalanced.symm (W.cutModel.fragment.π y)) :=
      congrArg W.words.bd (W.cutBalanced_inv y).symm
    _ = W.toWords.even (W.cutModel.d₁ y) := W.toWords.strict.chain (W.cutModel.fragment.π y)
    _ = _ := (evenRead_cut W (W.cutModel.d₁ y)).symm

variable [Nontrivial W.words.fragment.H0] (F : Anchor.Local.Fibre (originalPeifferCoordinates51 W))

/-- On the actual even generators the ordered second row, with one minus,
has the multiplication defect *in physical Λ*. The last term is F₁ of the
suspended product m₂(a,b), whose ordinary read is negative multiplication. -/
theorem originalLHBinaryPhysicalDefect53 (a b : F.frame.I)
    (ha : F.frame.wt a = -1) (hb : F.frame.wt b = -1) :
    W.words.bd (-(W.words.π (W.out1 ((basis W).ev (F.up.f [a,b]))))) =
      originalEvenRead53 W ((basis W).ev (F.up.f [a])) *
        originalEvenRead53 W ((basis W).ev (F.up.f [b])) +
      originalEvenRead53 W ((basis W).ev (unary F.up.f (F.m [a,b]))) := by
  let t := originalPeifferTransition51 W F
  let r := (basis W).ev (F.up.f [a,b])
  have g := ((basis W).strict (augmentation W)).grade
    ((COS.taylor (presentation W) t).grade [a,b])
  rw [(presentation W).taylorQ_word t [a,b] (by simp)] at g
  change r ∈ (full W).W (degree F.frame.wt [a,b]+1) at g
  have hr : r ∈ (full W).W (-1) := by simpa [degree,ha,hb] using g
  let y : W.cutModel.odd := ⟨r,(Windows.piece W.cutModel (Windows.signedInternal W) (-1)).le
    (((full W).tau_neg (by decide : (-1:ℤ) < 0)).ge hr)⟩
  have e := congrArg (originalEvenRead53 W) (fibreUpBinaryBoundary51 F a b)
  change originalEvenRead53 W ((basis W).ev (unary F.up.f (F.m [a,b]))) =
    originalEvenRead53 W (-((full W).d r) + koszulSign k (F.frame.wt a) •
      ((basis W).ev (F.up.f [a]) * (basis W).ev (F.up.f [b]))) at e
  simp only [ha, BarDesuspension.sign_neg_one, neg_one_smul, map_add, map_neg, map_mul] at e
  change W.words.bd (-(W.words.π (W.out1 y.val))) = _
  rw [map_neg,read_raw_boundary W y]
  change -(originalEvenRead53 W ((full W).d r)) = _
  rw [e]
  abel

#print axioms originalLHBinaryPhysicalDefect53
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress