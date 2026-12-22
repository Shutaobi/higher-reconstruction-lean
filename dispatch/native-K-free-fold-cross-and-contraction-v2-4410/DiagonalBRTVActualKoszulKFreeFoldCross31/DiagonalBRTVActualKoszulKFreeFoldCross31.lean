import HigherReconstruction.DiagonalBRTVNativeKoszulFoldTotal31
import HigherReconstruction.DiagonalBRTVActualKoszulReductionFreeCover31

/-! The genuine K-free extension K(P,F)⊗C is an absolute perfect
generator, in contrast to a quasi-zero object in the first derived
category. On the literal Fold sum the opposite cross column is an
explicit odd contraction. Here all four readbacks are on the actual
two columns of the already constructed K-free cone. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh
universe u
variable {k I : Type u} [Field k] (F : P k I) (C : BoundedCoh (P k I))
set_option maxRecDepth 4300

local notation "W" => literalKFreeCone31 F C

def literalKFreeFoldCrossAt31 (i : ℤ) :
    (W).base.cochain.X i →ₗ[P k I] (W).base.cochain.X (i+1) :=
  (LinearMap.inl (P k I) (C.cochain.X (i+1)) (C.cochain.X ((i+1)+1))).comp
    (LinearMap.snd (P k I) (C.cochain.X i) (C.cochain.X (i+1)))

theorem literalKFreeFoldCrossAt_read31 (i : ℤ) (x : (W).base.cochain.X i) :
    literalKFreeFoldCrossAt31 F C i x = (x.2,0) := rfl

def literalKFreeFoldCross31 : Module.End (P k I) (foldTotalCarrier31 (W)) :=
  DirectSum.toModule (P k I) ℤ _ fun i =>
    (foldTotalIn31 (W) (i+1)).comp (literalKFreeFoldCrossAt31 F C i)

theorem literalKFreeFoldCross_on31 (i : ℤ) (x : (W).base.cochain.X i) :
    literalKFreeFoldCross31 F C (foldTotalIn31 (W) i x) =
      foldTotalIn31 (W) (i+1) (literalKFreeFoldCrossAt31 F C i x) :=
  DirectSum.toModule_lof (R:=P k I) (M:=fun j : ℤ => (W).base.cochain.X j)
    (φ:=fun j => (foldTotalIn31 (W) (j+1)).comp (literalKFreeFoldCrossAt31 F C j)) i x

theorem literalKFreeFold_dCross_on31 (i : ℤ) (x : (W).base.cochain.X i) :
    foldTotalD31 (W) (literalKFreeFoldCross31 F C (foldTotalIn31 (W) i x)) =
      foldTotalIn31 (W) ((i+1)+1) (C.cochain.d (i+1) x.2,0) := by
  rw [literalKFreeFoldCross_on31, foldTotalD_on31, literalKFreeFoldCrossAt_read31]
  have h := literalKFreeCone_d31 F C (i+1)
    (show (literalKFreeConeBase31 F C).cochain.X (i+1) from (x.2,0))
  change foldTotalIn31 (W) ((i+1)+1)
    ((literalKFreeConeBase31 F C).cochain.d (i+1) (x.2,0)) = _
  rw [h]
  have hz : C.cochain.d ((i+1)+1) 0 = 0 := map_zero _
  rw [smul_zero,add_zero,hz,neg_zero]

theorem literalKFreeFold_crossD_on31 (i : ℤ) (x : (W).base.cochain.X i) :
    literalKFreeFoldCross31 F C (foldTotalD31 (W) (foldTotalIn31 (W) i x)) =
      foldTotalIn31 (W) ((i+1)+1) (-C.cochain.d (i+1) x.2,0) := by
  rw [foldTotalD_on31, literalKFreeFoldCross_on31, literalKFreeFoldCrossAt_read31]
  have h := literalKFreeCone_d31 F C i x
  change foldTotalIn31 (W) ((i+1)+1)
    (((literalKFreeConeBase31 F C).cochain.d i x).2,0) = _
  rw [h]

theorem literalKFreeFold_hCross_on31 (i : ℤ) (x : (W).base.cochain.X i) :
    foldTotalH31 (W) (literalKFreeFoldCross31 F C (foldTotalIn31 (W) i x)) =
      foldTotalIn31 (W) i (0,x.2) := by
  rw [literalKFreeFoldCross_on31, foldTotalH_on31, literalKFreeFoldCrossAt_read31]
  let y : (W).base.cochain.X (i+1) := (x.2,0)
  have hc := foldTotalIn_cast31 (W) (preDegree i (-1)) ((W).action.h (i+1) y)
  change foldTotalIn31 (W) i (actualKoszulHPrev31 (W) i y) = _ at hc
  exact hc.symm.trans (congrArg (foldTotalIn31 (W) i) (literalKFreeCone_hPrev_read31 F C i y))

theorem literalKFreeFold_crossH_on31 (i : ℤ) (x : (W).base.cochain.X i) :
    literalKFreeFoldCross31 F C (foldTotalH31 (W) (foldTotalIn31 (W) i x)) =
      foldTotalIn31 (W) i (x.1,0) := by
  rw [foldTotalH_on31, literalKFreeFoldCross_on31, literalKFreeFoldCrossAt_read31]
  let y : (W).base.cochain.X i := (x.1,0)
  have hc := foldTotalIn_cast31 (W) (literalKFreeHIndex31 i) y
  change foldTotalIn31 (W) (target i (-1)+1)
    ((literalKFreeConeH31 F C i x).2,0) = foldTotalIn31 (W) i y
  let e := literalKFreeHIndex31 i
  have hh : (literalKFreeConeH31 F C i x).2 = castComponent C e x.1 :=
    congrArg (fun z : (literalKFreeConeBase31 F C).cochain.X (target i (-1)) => z.2)
      (literalKFreeConeH_read31 F C i x)
  have hz := (castComponent C (congrArg (fun n : ℤ => n+1) e)).map_zero
  have hv : castComponent (literalKFreeConeBase31 F C) e y = (castComponent C e x.1,0) :=
    (literalKFreeCone_cast31 F C e y).trans (Prod.ext rfl hz)
  exact (congrArg (fun v => foldTotalIn31 (W) (target i (-1)+1) (v,0)) hh).trans
    ((congrArg (foldTotalIn31 (W) (target i (-1)+1)) hv).symm.trans hc)

#print axioms literalKFreeFoldCross_on31
#print axioms literalKFreeFold_dCross_on31
#print axioms literalKFreeFold_crossD_on31
#print axioms literalKFreeFold_hCross_on31
#print axioms literalKFreeFold_crossH_on31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
