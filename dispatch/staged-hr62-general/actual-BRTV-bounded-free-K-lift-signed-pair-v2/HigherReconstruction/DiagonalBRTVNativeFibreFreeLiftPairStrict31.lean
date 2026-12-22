import HigherReconstruction.DiagonalBRTVNativeFibreFreeLiftPairBase31

/-! The original free ε-column on the actual lifted two-slot carrier
still obeys h²=0 and dh+hd=F with the new d and its curvature term. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable {A : BoundedCoh R} (e : NativeBoundedFreeFrames31 A)
variable [IsDomain (P k I)] (hF : F ≠ 0)
set_option maxRecDepth 4300

local notation "C" => nativeFreeLiftPlainP31 (k:=k) (I:=I) e
local notation "W" => nativeFreeLiftPairedBase31 s e hF

def nativeFreeLiftPairH31 : Homogeneous (W) (W) (-1) :=
  literalKFreeConeH31 F (C)

theorem nativeFreeLiftPairH_read31 (i : ℤ) (x : (W).cochain.X i) :
    nativeFreeLiftPairH31 s e hF i x = (0,castComponent (C) (literalKFreeHIndex31 i) x.1) := rfl

theorem nativeFreeLiftPairH_sq31 :
    compose (nativeFreeLiftPairH31 s e hF) (nativeFreeLiftPairH31 s e hF) = 0 :=
  literalKFreeConeH_sq31 F (C)

theorem nativeFreeLiftPaired_cast31 {i j : ℤ} (u : i=j) (x : (W).cochain.X i) :
    castComponent (W) u x =
      (castComponent (C) u x.1,castComponent (C) (congrArg (fun n : ℤ => n+1) u) x.2) := by
  cases u
  rfl

omit [Algebra k R] [IsDomain (P k I)] in
private theorem nativeFreeLiftPlainCast_self31 {i : ℤ} (u : i=i) (x : (C).cochain.X i) :
    castComponent (C) u x = x := by
  cases u
  rfl

theorem nativeFreeLiftPair_dh31 :
    delta (-1) (nativeFreeLiftPairH31 s e hF) = F • idHom (W) := by
  funext i
  apply LinearMap.ext
  intro x
  change delta (-1) (nativeFreeLiftPairH31 s e hF) i x = F • x
  have hsg : degreeSign (P k I) (-1) = -1 := by simp [degreeSign]
  rw [delta_eval,nativeFreeLiftPairH_read31,nativeFreeLiftPairH_read31,
      nativeFreeLiftPaired_cast31,nativeFreeLiftPaired_cast31,hsg,neg_one_smul,sub_neg_eq_add]
  apply Prod.ext
  · change castComponent (C) (postDegree i (-1))
        ((nativeFreeLiftPairD31 s e (target i (-1)) (0,castComponent (C) (literalKFreeHIndex31 i) x.1)).1) +
      castComponent (C) (preDegree i (-1)) 0 = F • x.1
    rw [nativeFreeLiftPairD_read31]
    change castComponent (C) (postDegree i (-1))
        ((nativeFreeLiftD31 s e (target i (-1)) 0 : (C).cochain.X (target i (-1)+1)) + F • castComponent (C) (literalKFreeHIndex31 i) x.1) +
      castComponent (C) (preDegree i (-1)) 0 = F • x.1
    simp only [map_zero,zero_add,map_smul,castComponent_trans,add_zero]
    let u : i=i := (literalKFreeHIndex31 i).trans (postDegree i (-1))
    change F • castComponent (C) u x.1 = F • x.1
    exact congrArg (fun y : (C).cochain.X i => F • y) (nativeFreeLiftPlainCast_self31 e u x.1)
  · change castComponent (C) (congrArg (fun n : ℤ => n+1) (postDegree i (-1)))
        ((nativeFreeLiftPairD31 s e (target i (-1)) (0,castComponent (C) (literalKFreeHIndex31 i) x.1)).2) +
      castComponent (C) (congrArg (fun n : ℤ => n+1) (preDegree i (-1)))
        (castComponent (C) (literalKFreeHIndex31 (i+1)) ((nativeFreeLiftPairD31 s e i x).1)) = F • x.2
    rw [nativeFreeLiftPairD_read31,nativeFreeLiftPairD_read31]
    change castComponent (C) (congrArg (fun n : ℤ => n+1) (postDegree i (-1)))
        (-(nativeFreeLiftT31 s e (target i (-1)) 0 : (C).cochain.X ((target i (-1)+1)+1)) -
          (nativeFreeLiftD31 s e (target i (-1)+1) (castComponent (C) (literalKFreeHIndex31 i) x.1) :
            (C).cochain.X ((target i (-1)+1)+1))) +
      castComponent (C) (congrArg (fun n : ℤ => n+1) (preDegree i (-1)))
        (castComponent (C) (literalKFreeHIndex31 (i+1)) ((nativeFreeLiftD31 s e i x.1 : (C).cochain.X (i+1)) + F • x.2)) = F • x.2
    simp only [map_zero,neg_zero,zero_sub,map_neg,nativeFreeLiftD_cast31,castComponent_trans]
    let u₁ : i+1=i+1 := (congrArg (fun n : ℤ => n+1) (literalKFreeHIndex31 i)).trans
      (congrArg (fun n : ℤ => n+1) (postDegree i (-1)))
    let u₂ : i+1=i+1 := (literalKFreeHIndex31 (i+1)).trans
      (congrArg (fun n : ℤ => n+1) (preDegree i (-1)))
    change -castComponent (C) u₁ (nativeFreeLiftD31 s e i x.1) +
      castComponent (C) u₂ ((nativeFreeLiftD31 s e i x.1 : (C).cochain.X (i+1)) + F • x.2) = F • x.2
    rw [nativeFreeLiftPlainCast_self31 e u₁ (nativeFreeLiftD31 s e i x.1),
        nativeFreeLiftPlainCast_self31 e u₂ ((nativeFreeLiftD31 s e i x.1 : (C).cochain.X (i+1)) + F • x.2),neg_add_cancel_left]

def nativeFreeLiftStrictK31 : KoszulBounded31 F where
  base := W
  action := ⟨nativeFreeLiftPairH31 s e hF,nativeFreeLiftPairH_sq31 s e hF,nativeFreeLiftPair_dh31 s e hF⟩

#print axioms nativeFreeLiftPairH_sq31
#print axioms nativeFreeLiftPair_dh31
#print axioms nativeFreeLiftStrictK31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
