import HigherReconstruction.DiagonalBRTVCWBoundedFirstY
import HigherReconstruction.DiagonalBRTVCWCofaceNaturality

/-! Right composition with the actual arity-zero Theta of one native
chain map on the entire first Yoneda Hom complex. Both internal and
exterior parts are checked for every arity and total degree. No
assertion about products of two general cochains is made here. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedFirstYPre
open DiagonalTower (Chain)
open DiagonalClasses (H cls onH onH_cls)
open BoundedTheta (Carrier thetaChain thetaHomogeneous_positive)
open BoundedSourceTensor (sourceD sourceChain)
open CofaceNaturality (coface_pre)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

/-- In (7.1) the inner factor has filtration and total degree zero.
The right action is precomposition by the actual source tensor map. -/
def pre (f : Chain A.cochain B.cochain) (q : ℤ) (a : Carrier k B C q) :
    Carrier k A C q := fun p i =>
  (a p i).comp (atStage k (M:=A.term i) (N:=B.term i) p (f.app i))

private theorem sourceD_comm (f : Chain A.cochain B.cochain) (p : ℕ) (i : ℤ)
    (x : stage k (A.term i) p) :
    sourceD k B p i (atStage k (M:=A.term i) (N:=B.term i) p (f.app i) x) =
      atStage k (M:=A.term (i+1)) (N:=B.term (i+1)) p (f.app (i+1))
        (sourceD k A p i x) :=
  (sourceChain k (A:=A) (B:=B) p f).comm i x

theorem pre_internal (f : Chain A.cochain B.cochain) (q : ℤ) (a : Carrier k B C q) :
    BoundedInternal.internal k (A:=A) (B:=C) q (pre k (A:=A) (B:=B) (C:=C) f q a) =
      pre k (A:=A) (B:=B) (C:=C) f (q+1) (BoundedInternal.internal k (A:=B) (B:=C) q a) := by
  funext p i
  apply LinearMap.ext
  intro x
  simp only [pre, BoundedInternal.internal_apply, LinearMap.comp_apply]
  rw [sourceD_comm]

theorem pre_exterior (f : Chain A.cochain B.cochain) (q : ℤ) (a : Carrier k B C q) :
    BoundedExterior.exterior k (A:=A) (B:=C) q (pre k (A:=A) (B:=B) (C:=C) f q a) =
      pre k (A:=A) (B:=B) (C:=C) f (q+1) (BoundedExterior.exterior k (A:=B) (B:=C) q a) := by
  funext p i
  cases p with
  | zero => simp only [BoundedExterior.exterior, pre, LinearMap.zero_comp]
  | succ p =>
    apply LinearMap.ext
    intro x
    simp only [BoundedExterior.exterior, pre, LinearMap.comp_apply, LinearMap.smul_apply, coface_pre]

def preLinear (f : Chain A.cochain B.cochain) (q : ℤ) : Carrier k B C q →ₗ[k] Carrier k A C q where
  toFun := pre k (A:=A) (B:=B) (C:=C) f q
  map_add' _ _ := by
    funext p i
    exact LinearMap.ext fun _ => rfl
  map_smul' _ _ := by
    funext p i
    exact LinearMap.ext fun _ => rfl

def preChain (f : Chain A.cochain B.cochain) :
    Chain (BoundedFirstY.cochain k B C) (BoundedFirstY.cochain k A C) where
  app q := preLinear k (A:=A) (B:=B) (C:=C) f q
  comm q a := by
    calc
      _ = pre k (A:=A) (B:=B) (C:=C) f (q+1) (BoundedInternal.internal k q a) +
          pre k (A:=A) (B:=B) (C:=C) f (q+1) (BoundedExterior.exterior k q a) :=
        congrArg₂ (· + ·) (pre_internal k (A:=A) (B:=B) (C:=C) f q a)
          (pre_exterior k (A:=A) (B:=B) (C:=C) f q a)
      _ = _ := (preLinear k (A:=A) (B:=B) (C:=C) f (q+1)).map_add
          (BoundedInternal.internal k q a) (BoundedExterior.exterior k q a) |>.symm

def preHZero (f : Chain A.cochain B.cochain) :
    H (BoundedFirstY.cochain k B C) 0 →ₗ[k] H (BoundedFirstY.cochain k A C) 0 :=
  onH (preChain k (A:=A) (B:=B) (C:=C) f) 0

theorem pre_thetaChain (f : Chain A.cochain B.cochain) (g : Chain B.cochain C.cochain) :
    pre k (A:=A) (B:=B) (C:=C) f 0 (thetaChain k (A:=B) (B:=C) g) =
      thetaChain k (A:=A) (B:=C) (Chain.comp g f) := by
  funext p i
  cases p with
  | zero => exact (atZero_comp k (M:=A.term i) (N:=B.term i) (T:=C.term i) (f.app i) (g.app i)).symm
  | succ p => simp only [pre, thetaChain, thetaHomogeneous_positive, LinearMap.zero_comp]

theorem preHZero_thetaClass (f : Chain A.cochain B.cochain) (g : Chain B.cochain C.cochain) :
    preHZero k (A:=A) (B:=B) (C:=C) f (BoundedFirstY.thetaClass k (A:=B) (B:=C) g) =
      BoundedFirstY.thetaClass k (A:=A) (B:=C) (Chain.comp g f) := by
  unfold preHZero BoundedFirstY.thetaClass
  rw [onH_cls]
  apply congrArg (cls (BoundedFirstY.cochain k A C) 0)
  exact Subtype.ext (pre_thetaChain k f g)

#print axioms pre_internal
#print axioms pre_exterior
#print axioms preChain
#print axioms pre_thetaChain
#print axioms preHZero_thetaClass
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedFirstYPre
end
