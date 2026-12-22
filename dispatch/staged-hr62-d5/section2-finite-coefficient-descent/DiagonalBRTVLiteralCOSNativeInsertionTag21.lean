import HigherReconstruction.DiagonalBRTVLiteralCOSNativeInsertionValue21
import HigherReconstruction.DiagonalBRTVLiteralCOSNativeBlockEvalProjectionTags21

/-! The actual finite insertion sum read at its one target tag. This
uses both the decoded insertion value and the original quotient
one-block tag formula, without another coefficient read. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k B : Type} [Field k] {J : ℤ → Type}
  {Y : DiagonalDGA.Algebra k} {m : Ops k (Sigma J)} {f : List (Sigma J) → Letters k B}
variable (Z : Code Y B) (j : J 0) (T : ToDG Z (⟨0,j⟩ : Sigma J) m f)

theorem cornerTag_nativeInsertionValue21 (hm : ContactDescent.Small.Minimal (susp J) m)
    (w : List (Sigma J)) :
    cornerTag21 Y ((degree (susp J) w+1)+1) (nativeInsertionValue21 Z T hm w) =
      nativeBlockEval21 Z j T (projectedCobOneBlockLinear21 (k:=k) (⟨0,j⟩ : Sigma J)
        (insertionBar (susp J) m (word w))) := by
  classical
  let u : Sigma J := ⟨0,j⟩
  let v : Words k (Sigma J) := insertionBar (susp J) m (word w)
  let n := (degree (susp J) w+1)+1
  let t := cornerTag21 Y n
  let e := nativeBlockEval21 Z j T
  let Jbar := projectedCobOneBlockLinear21 (k:=k) u
  let L : Words k (Sigma J) →ₗ[k] CornerTotal21 Y := e.toLinearMap.comp Jbar
  let b (a : FreeMonoid (Sigma J)) (r : k) : Y.c.X n :=
    if ha : a ∈ v.support then
      r • cast (congrArg Y.c.X (congrArg (fun q : ℤ => q+1)
        (cosOriginalInsertion_coeff_grade21 hm w a ha))) (blockValue21 Z T (FreeMonoid.toList a))
    else 0
  have hb : nativeInsertionValue21 Z T hm w = v.sum b := rfl
  calc
    _ = t (v.sum b) := congrArg t hb
    _ = v.sum (fun a r => t (b a r)) := by rw [map_finsuppSum]
    _ = v.sum (fun a r => L (Finsupp.single a r)) := by
      refine Finsupp.sum_congr (fun a ha => ?_)
      let l := FreeMonoid.toList a
      let hdeg : degree (susp J) l+1=n :=
        congrArg (fun q : ℤ => q+1) (cosOriginalInsertion_coeff_grade21 hm w a ha)
      have hcoef : b a (v a) =
          v a • cast (congrArg Y.c.X hdeg) (blockValue21 Z T l) := dif_pos ha
      have hs : (Finsupp.single a (v a) : Words k (Sigma J)) = v a • word l := by
        change MonoidAlgebra.single a (v a) = v a • MonoidAlgebra.single a (1:k)
        rw [MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
      have hL : L (Finsupp.single a (v a)) =
          v a • e (projectedCobOneBlock21 (k:=k) u l) :=
        ((congrArg L hs).trans (map_smul L (v a) (word l))).trans
          (congrArg (fun z : CornerTotal21 Y => v a • z)
            (congrArg e (projectedCobOneBlockLinear_word21 (k:=k) u l)))
      calc
        _ = t (v a • cast (congrArg Y.c.X hdeg) (blockValue21 Z T l)) := congrArg t hcoef
        _ = v a • t (cast (congrArg Y.c.X hdeg) (blockValue21 Z T l)) := map_smul t _ _
        _ = v a • cornerTag21 Y (degree (susp J) l+1) (blockValue21 Z T l) :=
          congrArg (fun z : CornerTotal21 Y => v a • z) (cornerTag_cast21 Y hdeg (blockValue21 Z T l))
        _ = v a • e (projectedCobOneBlock21 (k:=k) u l) :=
          congrArg (fun z : CornerTotal21 Y => v a • z) (nativeBlockEval_projectedOneBlock_tag21 Z j T l).symm
        _ = _ := hL.symm
    _ = L (v.sum Finsupp.single) := by rw [map_finsuppSum]
    _ = _ := congrArg L (Finsupp.sum_single v)

#print axioms cornerTag_nativeInsertionValue21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
