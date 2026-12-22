import HigherReconstruction.DiagonalBRTVBoundedQuotientTargetEvalTransport31

/-! Evaluation commutes with left multiplication by an actual zero word
for every finite-support word. Only the supplied strict multiplication
equation on pairs of original zero arrows is used. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct
open BoundedCoh
open PointRecovery.Morita (Table)
universe u v w
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {O : Type w}
variable {T : Table.{u,v,w} k O} {obj : BoundedCoh R → O}
variable (G : WordTargetGen31 k K T obj)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def WordTargetZeroMul31 : Prop :=
  ∀ (A B C : BoundedCoh R) (p q n : ℤ) (e : q+p=n)
    (g : Homogeneous B C q) (f : Homogeneous A B p),
    G.onZero A C n (ULift.up (regrade ((add_comm p q).trans e) (compose g f))) =
      T.m (a:=obj A) (b:=obj B) (c:=obj C) e
        (G.onZero B C q (ULift.up g)) (G.onZero A B p (ULift.up f))

private theorem wordTargetAssocAt31 {a b c d : O} {p q r n m t : ℤ}
    (e : p+q=n) (h : n+r=t) (f : q+r=m) (h' : p+m=t)
    (x : (T.hom c d).X p) (y : (T.hom b c).X q) (z : (T.hom a b).X r) :
    T.m h (T.m e x y) z = T.m h' x (T.m f y z) := by
  cases f
  exact T.assoc e h x y z

theorem wordTargetBlockEval_post_pure31 (hg : WordTargetZeroMul31 k K G)
    {A B C : BoundedCoh R} {q : ℤ} (g : Homogeneous B C q)
    (n : ℕ) (p : ℤ) (i : OneIdx K) (f : Homogeneous i.1.val B (p+1-i.2))
    (v : (block k K A n i.1.val i.2 : Type (u+1))) :
    wordTargetBlockEval31 k K G A (n+1) C (p+q)
      (postBlock31 k K (A:=A) g p (n+1) (layerIn k K n p i (ULift.up f ⊗ₜ[k] v))) =
    T.m (a:=obj A) (b:=obj B) (c:=obj C) (add_comm q p) (G.onZero B C q (ULift.up g))
      (wordTargetBlockEval31 k K G A (n+1) B p (layerIn k K n p i (ULift.up f ⊗ₜ[k] v))) := by
  let e : q+(p+1-i.2)=(p+q)+1-i.2 := by omega
  rw [postBlock31_pure k K (A:=A) g p n i f v,
    wordTargetBlockEval31_layerIn,wordTargetBlockEval31_layerIn]
  have h := hg i.1.val B C (p+1-i.2) q ((p+q)+1-i.2) e g f
  change G.onZero i.1.val C ((p+q)+1-i.2)
    (ULift.up (regrade (show (p+1-i.2)+q=(p+q)+1-i.2 by omega) (compose g f))) = _ at h
  rw [h]
  exact wordTargetAssocAt31 (k:=k) (T:=T)
    (a:=obj A) (b:=obj i.1.val) (c:=obj B) (d:=obj C)
    (p:=q) (q:=p+1-i.2) (r:=i.2-1) (n:=(p+q)+1-i.2) (m:=p) (t:=p+q)
    e (by omega) (by omega) (add_comm q p)
    (G.onZero B C q (ULift.up g)) (G.onZero i.1.val B (p+1-i.2) (ULift.up f))
    (T.m (a:=obj A) (b:=obj i.1.val) (c:=obj i.1.val)
      (show (-1:ℤ)+i.2=i.2-1 by omega) (G.eps i.1.val i.1.property)
      (wordTargetBlockEval31 k K G A n i.1.val i.2 v))

theorem wordTargetBlockEval_post31 (hg : WordTargetZeroMul31 k K G)
    {A B C : BoundedCoh R} {q : ℤ} (g : Homogeneous B C q)
    (n : ℕ) (p : ℤ) (x : (block k K A n B p : Type (u+1))) :
    wordTargetBlockEval31 k K G A n C (p+q) (postBlock31 k K (A:=A) g p n x) =
      T.m (a:=obj A) (b:=obj B) (c:=obj C) (add_comm q p) (G.onZero B C q (ULift.up g))
        (wordTargetBlockEval31 k K G A n B p x) := by
  classical
  cases n with
  | zero =>
    cases x with
    | up f =>
      change G.onZero A C (p+q) (ULift.up (compose g f)) =
        T.m (a:=obj A) (b:=obj B) (c:=obj C) (add_comm q p)
          (G.onZero B C q (ULift.up g)) (G.onZero A B p (ULift.up f))
      have h := hg A B C p q (p+q) (add_comm q p) g f
      have hr : regrade ((add_comm p q).trans (add_comm q p)) (compose g f) = compose g f :=
        regrade_refl_word _
      rw [hr] at h
      exact h
  | succ n =>
    let L := (wordTargetBlockEval31 k K G A (n+1) C (p+q)).comp
      (postBlock31 k K (A:=A) g p (n+1))
    let N := (T.m (a:=obj A) (b:=obj B) (c:=obj C) (add_comm q p)
      (G.onZero B C q (ULift.up g))).comp (wordTargetBlockEval31 k K G A (n+1) B p)
    have h : L = N := by
      apply DirectSum.linearMap_ext (R:=k)
        (M:=fun i : OneIdx K => (block k K i.1.val 0 B (p+1-i.2) : Type (u+1)) ⊗[k]
          (block k K A n i.1.val i.2 : Type (u+1)))
      intro i
      apply TensorProduct.ext'
      intro a t
      cases a with
      | up f => exact wordTargetBlockEval_post_pure31 k K G hg g n p i f t
    exact LinearMap.congr_fun h x

theorem wordTargetEval_leftZero31 (hg : WordTargetZeroMul31 k K G)
    {A B C : BoundedCoh R} {q : ℤ} (g : Homogeneous B C q)
    (p : ℤ) (w : Word k K A B p) :
    wordTargetEval31 k K G A C (p+q) (concatWord31 k K p q (zeroWord k K g) w) =
    T.m (a:=obj A) (b:=obj B) (c:=obj C) (add_comm q p) (G.onZero B C q (ULift.up g))
      (wordTargetEval31 k K G A B p w) := by
  let L := (wordTargetEval31 k K G A C (p+q)).comp (concatWord31 k K p q (zeroWord k K g))
  let N := (T.m (a:=obj A) (b:=obj B) (c:=obj C) (add_comm q p)
    (G.onZero B C q (ULift.up g))).comp (wordTargetEval31 k K G A B p)
  have h : L = N := by
    apply DirectSum.linearMap_ext (R:=k)
      (M:=fun n : ℕ => (block k K A n B p : Type (u+1)))
    intro n
    apply LinearMap.ext
    intro x
    change wordTargetEval31 k K G A C (p+q)
        (concatWord31 k K p q (wordIn k K 0 q (ULift.up g)) (wordIn k K n p x)) =
      T.m (a:=obj A) (b:=obj B) (c:=obj C) (add_comm q p)
        (G.onZero B C q (ULift.up g)) (wordTargetEval31 k K G A B p (wordIn k K n p x))
    rw [concatWord31_wordIn_wordIn k K (A:=A) (B:=B) (C:=C) p q 0 n (ULift.up g) x,
      concatBlock31_zero k K (A:=A) (B:=B) (C:=C) p q n g x,
      wordTargetEval31_wordIn,wordTargetEval31_wordIn]
    exact wordTargetBlockEval_post31 k K G hg g n p x
  exact LinearMap.congr_fun h w

#print axioms wordTargetBlockEval_post_pure31
#print axioms wordTargetBlockEval_post31
#print axioms wordTargetEval_leftZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
