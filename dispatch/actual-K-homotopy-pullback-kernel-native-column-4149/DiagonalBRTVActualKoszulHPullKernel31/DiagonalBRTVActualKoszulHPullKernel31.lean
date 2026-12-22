import HigherReconstruction.DiagonalBRTVActualKoszulFiberProjection31
import HigherReconstruction.DiagonalBRTVActualKoszulStrictPullback31

/-! The actual homotopy pullback uses the existing native product and
the existing signed fibre of f fst − s snd. Its kernel column is the
same genuine fibre of s, entered as (−b, (0,y)). -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {X Y Z : KoszulBounded31 F} (f : X ⟶ Z) (s : Y ⟶ Z)

abbrev nativeKoszulHPullDiff31 : nativeKoszulProd31 X Y ⟶ Z :=
  nativeKoszulPullbackDiff31 f s

abbrev nativeKoszulHPull31 : KoszulBounded31 F :=
  nativeKoszulFiber31 (nativeKoszulHPullDiff31 f s)

def nativeKoszulHPull_left31 : nativeKoszulHPull31 f s ⟶ X :=
  nativeKoszulFiberProjection31 (nativeKoszulHPullDiff31 f s) ≫ nativeKoszulProd_fst31 X Y

def nativeKoszulHPull_right31 : nativeKoszulHPull31 f s ⟶ Y :=
  nativeKoszulFiberProjection31 (nativeKoszulHPullDiff31 f s) ≫ nativeKoszulProd_snd31 X Y

def nativeKoszulHPullKernelApp31 (i : ℤ) :
    (nativeKoszulFiber31 s).base.cochain.X i →ₗ[P k I] (nativeKoszulHPull31 f s).base.cochain.X i :=
  (-(LinearMap.fst (P k I) _ _)).prod
    ((castComponent (nativeKoszulProd31 X Y).base (nativeKoszulFiberBackIndex31 i).symm).comp
      ((0 : (nativeKoszulFiber31 s).base.cochain.X i →ₗ[P k I] X.base.cochain.X i).prod
        (nativeKoszulFiberSnd31 s i)))

theorem nativeKoszulHPullKernelApp_pair31 (i : ℤ) (b : Z.base.cochain.X (i+(-1)))
    (y : Y.base.cochain.X i) :
    nativeKoszulHPullKernelApp31 f s i (nativeKoszulFiberPair31 s i b y) =
      nativeKoszulFiberPair31 (nativeKoszulHPullDiff31 f s) i (-b) (0,y) := by
  change nativeKoszulFiberPair31 (nativeKoszulHPullDiff31 f s) i (-b)
      (0,nativeKoszulFiberSnd31 s i (nativeKoszulFiberPair31 s i b y)) = _
  rw [nativeKoszulFiberSnd_pair31]

theorem nativeKoszulHPullKernelApp_d31 (i : ℤ) (z : (nativeKoszulFiber31 s).base.cochain.X i) :
    (nativeKoszulHPull31 f s).base.cochain.d i (nativeKoszulHPullKernelApp31 f s i z) =
      nativeKoszulHPullKernelApp31 f s (i+1) ((nativeKoszulFiber31 s).base.cochain.d i z) := by
  rw [← nativeKoszulFiberPair_eta31 s i z,nativeKoszulHPullKernelApp_pair31,
    nativeKoszulFiber_d_normal31,nativeKoszulFiber_d_normal31,nativeKoszulHPullKernelApp_pair31]
  let b := z.1
  let y := nativeKoszulFiberSnd31 s i z
  let e := nativeKoszulFiberBackIndex31 i
  let a := nativeKoszulFiberNextIndex31 i
  change nativeKoszulFiberPair31 (nativeKoszulHPullDiff31 f s) (i+1)
      (-castComponent Z.base a
        (castComponent Z.base e (Z.base.cochain.d (i+(-1)) (-b)) +
          (f.val.app i 0 - s.val.app i y))) (X.base.cochain.d i 0,Y.base.cochain.d i y) =
    nativeKoszulFiberPair31 (nativeKoszulHPullDiff31 f s) (i+1)
      (-(-castComponent Z.base a
        (castComponent Z.base e (Z.base.cochain.d (i+(-1)) b) + s.val.app i y)))
      (0,Y.base.cochain.d i y)
  have he :
    castComponent Z.base e (Z.base.cochain.d (i+(-1)) (-b)) + (f.val.app i 0 - s.val.app i y) =
      -(castComponent Z.base e (Z.base.cochain.d (i+(-1)) b) + s.val.app i y) := by
    rw [map_neg,map_neg,map_zero,zero_sub]
    abel
  rw [he,map_neg,neg_neg,map_zero]

theorem nativeKoszulHPullKernelApp_h31 (i : ℤ) (z : (nativeKoszulFiber31 s).base.cochain.X i) :
    nativeKoszulHPullKernelApp31 f s (target i (-1)) ((nativeKoszulFiber31 s).action.h i z) =
      (nativeKoszulHPull31 f s).action.h i (nativeKoszulHPullKernelApp31 f s i z) := by
  rw [← nativeKoszulFiberPair_eta31 s i z,nativeKoszulFiber_h_normal31,
    nativeKoszulHPullKernelApp_pair31,nativeKoszulHPullKernelApp_pair31,nativeKoszulFiber_h_normal31]
  let b := z.1
  let y := nativeKoszulFiberSnd31 s i z
  let e := nativeKoszulFiberHIndex31 i
  change nativeKoszulFiberPair31 (nativeKoszulHPullDiff31 f s) (target i (-1))
      (-(-castComponent Z.base e (Z.action.h (i+(-1)) b))) (0,Y.action.h i y) =
    nativeKoszulFiberPair31 (nativeKoszulHPullDiff31 f s) (target i (-1))
      (-castComponent Z.base e (Z.action.h (i+(-1)) (-b))) (X.action.h i 0,Y.action.h i y)
  rw [map_neg,map_neg,map_zero]

def nativeKoszulHPullKernelIn31 : nativeKoszulFiber31 s ⟶ nativeKoszulHPull31 f s :=
  ⟨{app := nativeKoszulHPullKernelApp31 f s,comm := nativeKoszulHPullKernelApp_d31 f s},
    nativeKoszulHPullKernelApp_h31 f s⟩

theorem nativeKoszulHPull_left_pair31 (i : ℤ) (b : Z.base.cochain.X (i+(-1)))
    (x : X.base.cochain.X i) (y : Y.base.cochain.X i) :
    (nativeKoszulHPull_left31 f s).val.app i
      (nativeKoszulFiberPair31 (nativeKoszulHPullDiff31 f s) i b (x,y)) = x :=
  congrArg Prod.fst (nativeKoszulFiberSnd_pair31 (nativeKoszulHPullDiff31 f s) i b (x,y))

theorem nativeKoszulHPull_right_pair31 (i : ℤ) (b : Z.base.cochain.X (i+(-1)))
    (x : X.base.cochain.X i) (y : Y.base.cochain.X i) :
    (nativeKoszulHPull_right31 f s).val.app i
      (nativeKoszulFiberPair31 (nativeKoszulHPullDiff31 f s) i b (x,y)) = y :=
  congrArg Prod.snd (nativeKoszulFiberSnd_pair31 (nativeKoszulHPullDiff31 f s) i b (x,y))

#print axioms nativeKoszulHPullKernelIn31
#print axioms nativeKoszulHPull_left_pair31
#print axioms nativeKoszulHPull_right_pair31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
