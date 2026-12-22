import HigherReconstruction.DiagonalBRTVCWBoundedFirstY
import HigherReconstruction.DiagonalBRTVCWCofaceNaturality

/-! Left composition with the actual arity-zero Theta of one native
chain map on the entire first Yoneda Hom complex. The target action
uses the actual displaced output degree in each arity. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedFirstYPost
open DiagonalTower (Chain)
open DiagonalClasses (H cls onH onH_cls)
open BoundedTheta (Carrier effectiveDegree thetaChain thetaHomogeneous_positive)
open BoundedCoh (target target_eq castComponent)
open BoundedSourceTensor (sourceD)
open CofaceNaturality (coface_post)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

private abbrev idx (q : ℤ) (p : ℕ) (i : ℤ) := target i (effectiveDegree q p)

def termMap (f : Chain B.cochain C.cochain) (j : ℤ) :
    stage k (B.term j) 0 →ₗ[k] stage k (C.term j) 0 :=
  atZero k (M:=B.term j) (N:=C.term j) (f.app j)

/-- The outer Theta has filtration degree zero, so the (7.1) sign
and the operation on the arity indices are the identity. -/
def post (f : Chain B.cochain C.cochain) (q : ℤ) (a : Carrier k A B q) : Carrier k A C q :=
  fun p i => (termMap k (B:=B) (C:=C) f (idx q p i)).comp (a p i)

private def move (D : BoundedCoh R) {i j : ℤ} (h : i = j) :
    stage k (D.term i) 0 →ₗ[k] stage k (D.term j) 0 :=
  atZero k (castComponent D h)

private theorem termMap_move (f : Chain B.cochain C.cochain) {i j : ℤ}
    (h : i = j) (x : stage k (B.term i) 0) :
    termMap k (B:=B) (C:=C) f j (move k B h x) =
      move k C h (termMap k (B:=B) (C:=C) f i x) := by
  cases h
  rfl

private theorem termMap_d (f : Chain B.cochain C.cochain) (i : ℤ)
    (x : stage k (B.term i) 0) :
    sourceD k C 0 i (termMap k (B:=B) (C:=C) f i x) =
      termMap k (B:=B) (C:=C) f (i+1) (sourceD k B 0 i x) :=
  f.comm i x

private theorem effective_eq (q : ℤ) (p : ℕ) : effectiveDegree q p = q - (p : ℤ) := by
  cases p with
  | zero => exact (sub_zero q).symm
  | succ p => rfl

private theorem post_idx (q : ℤ) (p : ℕ) (i : ℤ) : idx q p i + 1 = idx (q+1) p i := by
  simp only [idx, target_eq, effective_eq]
  omega

private theorem pre_idx (q : ℤ) (p : ℕ) (i : ℤ) : idx q p (i+1) = idx (q+1) p i := by
  simp only [idx, target_eq, effective_eq]
  omega

private theorem postD_comm (f : Chain B.cochain C.cochain) (q : ℤ) (p : ℕ) (i : ℤ)
    (x : stage k (B.term (idx q p i)) 0) :
    BoundedInternal.postD k C q p i (termMap k (B:=B) (C:=C) f (idx q p i) x) =
      termMap k (B:=B) (C:=C) f (idx (q+1) p i) (BoundedInternal.postD k B q p i x) := by
  change move k C (post_idx q p i)
      (sourceD k C 0 (idx q p i) (termMap k (B:=B) (C:=C) f (idx q p i) x)) =
    termMap k (B:=B) (C:=C) f (idx (q+1) p i)
      (move k B (post_idx q p i) (sourceD k B 0 (idx q p i) x))
  rw [termMap_d, termMap_move]

private theorem preCast_comm (f : Chain B.cochain C.cochain) (q : ℤ) (p : ℕ) (i : ℤ)
    (x : stage k (B.term (idx q p (i+1))) 0) :
    BoundedInternal.preCast k C q p i (termMap k (B:=B) (C:=C) f (idx q p (i+1)) x) =
      termMap k (B:=B) (C:=C) f (idx (q+1) p i) (BoundedInternal.preCast k B q p i x) :=
  (termMap_move k f (pre_idx q p i) x).symm

private theorem exteriorCast_comm (f : Chain B.cochain C.cochain) (q : ℤ) (p : ℕ) (i : ℤ)
    (x : stage k (B.term (idx q p i)) 0) :
    BoundedExterior.exteriorCast k C q p i (termMap k (B:=B) (C:=C) f (idx q p i) x) =
      termMap k (B:=B) (C:=C) f (idx (q+1) (p+1) i) (BoundedExterior.exteriorCast k B q p i x) :=
  (termMap_move k f (BoundedExterior.exteriorIndex q p i) x).symm

theorem post_internal (f : Chain B.cochain C.cochain) (q : ℤ) (a : Carrier k A B q) :
    BoundedInternal.internal k (A:=A) (B:=C) q (post k (A:=A) (B:=B) (C:=C) f q a) =
      post k (A:=A) (B:=B) (C:=C) f (q+1) (BoundedInternal.internal k (A:=A) (B:=B) q a) := by
  funext p i
  apply LinearMap.ext
  intro x
  simp only [post, BoundedInternal.internal_apply, LinearMap.comp_apply, map_sub, map_smul]
  rw [postD_comm, preCast_comm]

theorem post_exterior (f : Chain B.cochain C.cochain) (q : ℤ) (a : Carrier k A B q) :
    BoundedExterior.exterior k (A:=A) (B:=C) q (post k (A:=A) (B:=B) (C:=C) f q a) =
      post k (A:=A) (B:=B) (C:=C) f (q+1) (BoundedExterior.exterior k (A:=A) (B:=B) q a) := by
  funext p i
  cases p with
  | zero => simp only [BoundedExterior.exterior, post, LinearMap.comp_zero]
  | succ p =>
    apply LinearMap.ext
    intro x
    simp only [BoundedExterior.exterior, post, LinearMap.comp_apply, LinearMap.smul_apply,
      map_smul, termMap, coface_post]
    exact congrArg (fun z => BoundedExterior.exteriorSign k q • z)
      (exteriorCast_comm k f q p i (GenericTensorDescend.coface k R (A.term i) p 0 (a p i) x))

def postLinear (f : Chain B.cochain C.cochain) (q : ℤ) : Carrier k A B q →ₗ[k] Carrier k A C q where
  toFun := post k (A:=A) (B:=B) (C:=C) f q
  map_add' a b := by
    funext p i
    apply LinearMap.ext
    intro x
    exact (termMap k (B:=B) (C:=C) f (idx q p i)).map_add (a p i x) (b p i x)
  map_smul' c a := by
    funext p i
    apply LinearMap.ext
    intro x
    exact (termMap k (B:=B) (C:=C) f (idx q p i)).map_smul c (a p i x)

def postChain (f : Chain B.cochain C.cochain) :
    Chain (BoundedFirstY.cochain k A B) (BoundedFirstY.cochain k A C) where
  app q := postLinear k (A:=A) (B:=B) (C:=C) f q
  comm q a := by
    calc
      _ = post k (A:=A) (B:=B) (C:=C) f (q+1) (BoundedInternal.internal k q a) +
          post k (A:=A) (B:=B) (C:=C) f (q+1) (BoundedExterior.exterior k q a) :=
        congrArg₂ (· + ·) (post_internal k (A:=A) (B:=B) (C:=C) f q a)
          (post_exterior k (A:=A) (B:=B) (C:=C) f q a)
      _ = _ := (postLinear k (A:=A) (B:=B) (C:=C) f (q+1)).map_add
          (BoundedInternal.internal k q a) (BoundedExterior.exterior k q a) |>.symm

def postHZero (f : Chain B.cochain C.cochain) :
    H (BoundedFirstY.cochain k A B) 0 →ₗ[k] H (BoundedFirstY.cochain k A C) 0 :=
  onH (postChain k (A:=A) (B:=B) (C:=C) f) 0

theorem post_thetaChain (f : Chain A.cochain B.cochain) (g : Chain B.cochain C.cochain) :
    post k (A:=A) (B:=B) (C:=C) g 0 (thetaChain k (A:=A) (B:=B) f) =
      thetaChain k (A:=A) (B:=C) (Chain.comp g f) := by
  funext p i
  cases p with
  | zero => exact (atZero_comp k (M:=A.term i) (N:=B.term i) (T:=C.term i) (f.app i) (g.app i)).symm
  | succ p => simp only [post, thetaChain, thetaHomogeneous_positive, LinearMap.comp_zero]

theorem postHZero_thetaClass (f : Chain A.cochain B.cochain) (g : Chain B.cochain C.cochain) :
    postHZero k (A:=A) (B:=B) (C:=C) g (BoundedFirstY.thetaClass k (A:=A) (B:=B) f) =
      BoundedFirstY.thetaClass k (A:=A) (B:=C) (Chain.comp g f) := by
  unfold postHZero BoundedFirstY.thetaClass
  rw [onH_cls]
  apply congrArg (cls (BoundedFirstY.cochain k A C) 0)
  exact Subtype.ext (post_thetaChain k f g)

#print axioms post_internal
#print axioms post_exterior
#print axioms postChain
#print axioms post_thetaChain
#print axioms postHZero_thetaClass
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedFirstYPost
end
