import HigherReconstruction.PaperJoins.Sec033ActualLiteralUpperHomPeriodScale

/-! The literal triangular algebra of the original homotopy comparison
has the common Laurent action on all three components, including its
off-diagonal Hom. The identities below use exactly its original matrix
differential and product. This lets both strict dg projections carry
the same period, not just quasi-isomorphism on cohomology. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Upper
open HigherReconstruction.DiagonalRight HigherReconstruction.DiagonalTower
open HigherReconstruction.DiagonalCurved HigherReconstruction.DiagonalWeights
open HigherReconstruction.DiagonalDGA HigherReconstruction.DiagonalTensor
open HigherReconstruction.FormalDiagonalHessian
open StrictMaps
universe u v
variable {A : Type u} [CommRing A] {p : Periodic A}
variable {k : Type v} [Field k] (φ : k→+* A)
variable {U V : Probe A p} {f : Ar U V 0} (hf : (H U V).d 0 f=0)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

def literalTriScale33 (s : ℤ) {n m : ℤ} (e : n+2*s=m) :
    T U V n →ₗ[A] T U V m where
  toFun x :=
    (literalHomScale33 U U s e x.1,
     literalHomScale33 V V s e x.2.1,
     literalHomScale33 U V s (show n-1+2*s=m-1 by omega) x.2.2)
  map_add' x y := Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _) (map_add _ _ _))
  map_smul' c x := Prod.ext (map_smul _ _ _) (Prod.ext (map_smul _ _ _) (map_smul _ _ _))

private theorem literalTriScale_inverse33 (s : ℤ) {n m : ℤ} (e : n+2*s=m)
    (e' : m+2*(-s)=n) (x : T U V n) :
    literalTriScale33 (U:=U) (V:=V) (-s) e' (literalTriScale33 s e x)=x :=
  Prod.ext (literalHomScale_inverse33 U U s e e' x.1)
    (Prod.ext (literalHomScale_inverse33 V V s e e' x.2.1)
      (literalHomScale_inverse33 U V s _ _ x.2.2))

def literalTriPeriodUp33 (n : ℤ) :
    (over φ (triangular hf)).c.X n ≃ₗ[k] (over φ (triangular hf)).c.X (n+2) where
  toFun := literalTriScale33 1 (by ring)
  invFun := literalTriScale33 (-1) (by ring)
  left_inv := literalTriScale_inverse33 1 _ _
  right_inv x := by
    have h := literalTriScale_inverse33 (-1) (by ring : n+2+2*(-1)=n)
      (by ring : n+2*(-(-1))=n+2) x
    exact h
  map_add' x y := map_add (literalTriScale33 (U:=U) (V:=V) 1 (by ring : n+2*1=n+2)) x y
  map_smul' c x := by
    let L : T U V n →ₗ[A] T U V (n+2) := literalTriScale33 1 (by ring)
    let z : T U V n := x
    change L (φ c • z)=φ c • L z
    exact map_smul L (φ c) z

theorem literalTriUp_first33 (n : ℤ) (x : T U V n) (z : U.space) :
    (literalTriPeriodUp33 φ hf n x).1.val z=literalLaurentPower33 A 1 • x.1.val z := rfl

theorem literalTriUp_second33 (n : ℤ) (x : T U V n) (z : V.space) :
    (literalTriPeriodUp33 φ hf n x).2.1.val z=literalLaurentPower33 A 1 • x.2.1.val z := rfl

theorem literalTriUp_off33 (n : ℤ) (x : T U V n) (z : U.space) :
    (literalTriPeriodUp33 φ hf n x).2.2.val z=literalLaurentPower33 A 1 • x.2.2.val z := rfl

private theorem literalTriVal_heq33 {n m : ℤ} (e : n=m) {x : T U V n} {y : T U V m}
    (h₁ : x.1.val=y.1.val) (h₂ : x.2.1.val=y.2.1.val) (h₃ : x.2.2.val=y.2.2.val) :
    HEq x y := by
  subst m
  exact heq_of_eq (Prod.ext (Subtype.ext h₁) (Prod.ext (Subtype.ext h₂) (Subtype.ext h₃)))

private theorem literalTwist_smul33 {M : Type*} [AddCommGroup M] [Module (Periodic A) M]
    (n : ℤ) (c : Periodic A) (z : M) : twist n (c • z)=c • twist n z := by
  unfold twist
  split
  · rfl
  · rw [smul_neg]

private theorem literalTwist_addTwo_smul33 {M : Type*} [AddCommGroup M] [Module (Periodic A) M]
    (n : ℤ) (c : Periodic A) (z : M) : twist (n+2) (c • z)=c • twist n z := by
  unfold twist
  rw [show (n+2)%2=n%2 by omega]
  split
  · rfl
  · rw [smul_neg]

theorem literalTriPeriodCommute33 (n : ℤ) (x : (over φ (triangular hf)).c.X n) :
    HEq ((over φ (triangular hf)).c.d (n+2) (literalTriPeriodUp33 φ hf n x))
      (literalTriPeriodUp33 φ hf (n+1) ((over φ (triangular hf)).c.d n x)) := by
  apply literalTriVal_heq33 (U:=U) (V:=V) (show n+2+1=n+1+2 by omega)
  · apply LinearMap.ext
    intro z
    change ((matrix hf).d (n+2) (literalTriPeriodUp33 φ hf n x)).1.val z =
      (literalTriPeriodUp33 φ hf (n+1) ((matrix hf).d n x)).1.val z
    rw [ff_d,literalTriUp_first33,literalTriUp_first33,literalTriUp_first33,ff_d,map_smul,
      literalTwist_addTwo_smul33,smul_sub]
  · apply LinearMap.ext
    intro z
    change ((matrix hf).d (n+2) (literalTriPeriodUp33 φ hf n x)).2.1.val z =
      (literalTriPeriodUp33 φ hf (n+1) ((matrix hf).d n x)).2.1.val z
    rw [ss_d,literalTriUp_second33,literalTriUp_second33,literalTriUp_second33,ss_d,map_smul,
      literalTwist_addTwo_smul33,smul_sub]
  · apply LinearMap.ext
    intro z
    change ((matrix hf).d (n+2) (literalTriPeriodUp33 φ hf n x)).2.2.val z =
      (literalTriPeriodUp33 φ hf (n+1) ((matrix hf).d n x)).2.2.val z
    rw [block_d,literalTriUp_first33,literalTriUp_second33,literalTriUp_off33,
      literalTriUp_off33,literalTriUp_off33,block_d,map_smul,map_smul,
      show n+2-1=(n-1)+2 by omega,literalTwist_addTwo_smul33,smul_sub,smul_sub]
    rw [smul_sub]

theorem literalTriPeriodMulLeft33 (a b : ℤ)
    (x : (over φ (triangular hf)).c.X a) (y : (over φ (triangular hf)).c.X b) :
    HEq ((over φ (triangular hf)).m (rfl : (a+2)+b=(a+2)+b) (literalTriPeriodUp33 φ hf a x) y)
      (literalTriPeriodUp33 φ hf (a+b) ((over φ (triangular hf)).m (rfl : a+b=a+b) x y)) := by
  apply literalTriVal_heq33 (U:=U) (V:=V) (show a+2+b=a+b+2 by omega)
  · apply LinearMap.ext
    intro z
    change (prod rfl (literalTriPeriodUp33 φ hf a x) y).1.val z =
      (literalTriPeriodUp33 φ hf (a+b) (prod rfl x y)).1.val z
    rw [ff,literalTriUp_first33,literalTriUp_first33,ff]
  · apply LinearMap.ext
    intro z
    change (prod rfl (literalTriPeriodUp33 φ hf a x) y).2.1.val z =
      (literalTriPeriodUp33 φ hf (a+b) (prod rfl x y)).2.1.val z
    rw [ss,literalTriUp_second33,literalTriUp_second33,ss]
  · apply LinearMap.ext
    intro z
    change (prod rfl (literalTriPeriodUp33 φ hf a x) y).2.2.val z =
      (literalTriPeriodUp33 φ hf (a+b) (prod rfl x y)).2.2.val z
    rw [block,literalTriUp_off33,literalTriUp_second33,literalTriUp_off33,block,
      literalTwist_addTwo_smul33,smul_add]

theorem literalTriPeriodMulRight33 (a b : ℤ)
    (x : (over φ (triangular hf)).c.X a) (y : (over φ (triangular hf)).c.X b) :
    HEq ((over φ (triangular hf)).m (rfl : a+(b+2)=a+(b+2)) x (literalTriPeriodUp33 φ hf b y))
      (literalTriPeriodUp33 φ hf (a+b) ((over φ (triangular hf)).m (rfl : a+b=a+b) x y)) := by
  apply literalTriVal_heq33 (U:=U) (V:=V) (show a+(b+2)=(a+b)+2 by omega)
  · apply LinearMap.ext
    intro z
    change (prod rfl x (literalTriPeriodUp33 φ hf b y)).1.val z =
      (literalTriPeriodUp33 φ hf (a+b) (prod rfl x y)).1.val z
    rw [ff,literalTriUp_first33,map_smul,literalTriUp_first33,ff]
  · apply LinearMap.ext
    intro z
    change (prod rfl x (literalTriPeriodUp33 φ hf b y)).2.1.val z =
      (literalTriPeriodUp33 φ hf (a+b) (prod rfl x y)).2.1.val z
    rw [ss,literalTriUp_second33,map_smul,literalTriUp_second33,ss]
  · apply LinearMap.ext
    intro z
    change (prod rfl x (literalTriPeriodUp33 φ hf b y)).2.2.val z =
      (literalTriPeriodUp33 φ hf (a+b) (prod rfl x y)).2.2.val z
    rw [block,literalTriUp_first33,literalTriUp_off33,map_smul,map_smul,
      literalTriUp_off33,block,literalTwist_smul33,smul_add]

def literalTriPeriodicDG33 : ActualPeriodicDG33 (over φ (triangular hf)) where
  period := {up := literalTriPeriodUp33 φ hf, commute := literalTriPeriodCommute33 φ hf}
  mul_left := literalTriPeriodMulLeft33 φ hf
  mul_right := literalTriPeriodMulRight33 φ hf

#print axioms literalTriPeriodUp33
#print axioms literalTriPeriodCommute33
#print axioms literalTriPeriodMulLeft33
#print axioms literalTriPeriodMulRight33
#print axioms literalTriPeriodicDG33
end HigherReconstruction.Characteristic.Upper
