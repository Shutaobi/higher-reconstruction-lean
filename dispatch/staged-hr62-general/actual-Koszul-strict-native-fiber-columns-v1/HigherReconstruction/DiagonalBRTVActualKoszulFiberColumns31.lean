import HigherReconstruction.DiagonalBRTVActualKoszulCone31

/-! The genuine strict K homotopy fibre is the already verified K
cone shifted by −1. This file fixes its two normalized columns
without introducing a different cochain or changing the sign convention. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F} (s : A ⟶ B)

def nativeKoszulFiber31 : KoszulBounded31 F :=
  (nativeKoszulCone31 s).nativeKoszulShift31 (-1)

theorem nativeKoszulFiberBackIndex31 (i : ℤ) : (i + (-1)) + 1 = i := by omega
theorem nativeKoszulFiberNextIndex31 (i : ℤ) : i = (i+1)+(-1) := by omega
private theorem fiberDiffIndex31 (i : ℤ) : (i+(-1))+1 = (i+1)+(-1) := by omega
theorem nativeKoszulFiberHIndex31 (i : ℤ) :
    target (i+(-1)) (-1) = target i (-1)+(-1) := by
  simp only [target_eq]; omega

def nativeKoszulFiberPair31 (i : ℤ) (b : B.base.cochain.X (i+(-1)))
    (a : A.base.cochain.X i) : (nativeKoszulFiber31 s).base.cochain.X i :=
  (b,castComponent A.base (nativeKoszulFiberBackIndex31 i).symm a)

def nativeKoszulFiberSnd31 (i : ℤ) :
    (nativeKoszulFiber31 s).base.cochain.X i →ₗ[P k I] A.base.cochain.X i :=
  (castComponent A.base (nativeKoszulFiberBackIndex31 i)).comp (LinearMap.snd (P k I) _ _)

theorem nativeKoszulFiberSnd_pair31 (i : ℤ) (b : B.base.cochain.X (i+(-1)))
    (a : A.base.cochain.X i) :
    nativeKoszulFiberSnd31 s i (nativeKoszulFiberPair31 s i b a) = a := by
  exact (castComponent_trans A.base (nativeKoszulFiberBackIndex31 i).symm
    (nativeKoszulFiberBackIndex31 i) a).trans rfl

theorem nativeKoszulFiberPair_eta31 (i : ℤ) (x : (nativeKoszulFiber31 s).base.cochain.X i) :
    nativeKoszulFiberPair31 s i x.1 (nativeKoszulFiberSnd31 s i x) = x := by
  apply Prod.ext
  · rfl
  · exact (castComponent_trans A.base (nativeKoszulFiberBackIndex31 i)
      (nativeKoszulFiberBackIndex31 i).symm x.2).trans rfl

private theorem fiberNeg31 : degreeSign (P k I) (-1) = -1 := by simp [degreeSign]
private theorem fiberPos31 : degreeSign (P k I) 1 = -1 := by simp [degreeSign]

theorem nativeKoszulFiber_d_normal31 (i : ℤ) (b : B.base.cochain.X (i+(-1)))
    (a : A.base.cochain.X i) :
    (nativeKoszulFiber31 s).base.cochain.d i (nativeKoszulFiberPair31 s i b a) =
      nativeKoszulFiberPair31 s (i+1)
        (-castComponent B.base (nativeKoszulFiberNextIndex31 i)
          (castComponent B.base (nativeKoszulFiberBackIndex31 i)
            (B.base.cochain.d (i+(-1)) b) + s.val.app i a))
        (A.base.cochain.d i a) := by
  change degreeSign (P k I) (-1) •
      castComponent (nativeKoszulConeBase31 s) (fiberDiffIndex31 i)
        ((nativeKoszulConeBase31 s).cochain.d (i+(-1))
          (b,castComponent A.base (nativeKoszulFiberBackIndex31 i).symm a)) = _
  rw [nativeKoszulCone_d31,nativeKoszulCone_cast31]
  apply Prod.ext
  · change degreeSign (P k I) (-1) •
        castComponent B.base (fiberDiffIndex31 i)
          (B.base.cochain.d (i+(-1)) b + s.val.app ((i+(-1))+1)
            (castComponent A.base (nativeKoszulFiberBackIndex31 i).symm a)) =
        -castComponent B.base (nativeKoszulFiberNextIndex31 i)
          (castComponent B.base (nativeKoszulFiberBackIndex31 i)
            (B.base.cochain.d (i+(-1)) b) + s.val.app i a)
    simp only [fiberNeg31,neg_one_smul,map_add,nativeKoszul_chain_app_cast31,castComponent_trans]
  · change degreeSign (P k I) (-1) •
      castComponent (nativeShift31 A.base 1) (fiberDiffIndex31 i)
        (degreeSign (P k I) 1 •
          (A.base.cochain.d ((i+(-1))+1)
            (castComponent A.base (nativeKoszulFiberBackIndex31 i).symm a))) =
      castComponent A.base (nativeKoszulFiberBackIndex31 (i+1)).symm (A.base.cochain.d i a)
    simp only [fiberNeg31,fiberPos31,neg_one_smul,nativeShift31_cast,map_neg,neg_neg,
      castComponent_d,castComponent_trans]

theorem nativeKoszulFiber_h_normal31 (i : ℤ) (b : B.base.cochain.X (i+(-1)))
    (a : A.base.cochain.X i) :
    (nativeKoszulFiber31 s).action.h i (nativeKoszulFiberPair31 s i b a) =
      nativeKoszulFiberPair31 s (target i (-1))
        (-castComponent B.base (nativeKoszulFiberHIndex31 i) (B.action.h (i+(-1)) b))
        (A.action.h i a) := by
  change degreeSign (P k I) (-1) •
      castComponent (nativeKoszulConeBase31 s) (nativeKoszulFiberHIndex31 i)
        (nativeKoszulConeH31 s (i+(-1))
          (b,castComponent A.base (nativeKoszulFiberBackIndex31 i).symm a)) = _
  rw [nativeKoszulConeH_app31,nativeKoszulCone_cast31]
  apply Prod.ext
  · change degreeSign (P k I) (-1) •
        castComponent B.base (nativeKoszulFiberHIndex31 i) (B.action.h (i+(-1)) b) =
        -castComponent B.base (nativeKoszulFiberHIndex31 i) (B.action.h (i+(-1)) b)
    rw [fiberNeg31,neg_one_smul]
  · let e : target ((i+(-1))+1) (-1) = target (i+(-1)) (-1)+1 := by
      simp only [target_eq]; omega
    change degreeSign (P k I) (-1) •
      castComponent (nativeShift31 A.base 1) (nativeKoszulFiberHIndex31 i)
        (degreeSign (P k I) 1 • castComponent A.base e
          (A.action.h ((i+(-1))+1)
            (castComponent A.base (nativeKoszulFiberBackIndex31 i).symm a))) =
      castComponent A.base (nativeKoszulFiberBackIndex31 (target i (-1))).symm (A.action.h i a)
    simp only [fiberNeg31,fiberPos31,neg_one_smul,nativeShift31_cast,map_neg,neg_neg,
      action_h_cast31,castComponent_trans]

#print axioms nativeKoszulFiberSnd_pair31
#print axioms nativeKoszulFiberPair_eta31
#print axioms nativeKoszulFiber_d_normal31
#print axioms nativeKoszulFiber_h_normal31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
