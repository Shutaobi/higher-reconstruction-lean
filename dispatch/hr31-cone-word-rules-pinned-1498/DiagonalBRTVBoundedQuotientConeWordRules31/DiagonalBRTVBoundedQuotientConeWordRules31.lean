import HigherReconstruction.DiagonalBRTVBoundedQuotientWordEpsilonContractible31

/-! Typed composition and signed differential rules in the actual finite-support
word complex. Only equality of integer degrees is used in the transports. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C D : BoundedCoh R}

private theorem cwt_cast31 {p q : ℤ} (e : p = q) (w : Word k K A B p) :
    concatWordTransport31 k K e w = cast (congrArg (Word k K A B) e) w := by
  cases e
  rfl

private theorem cwt_trans31 {p q r : ℤ} (e : p = q) (f : q = r) (w : Word k K A B p) :
    concatWordTransport31 k K f (concatWordTransport31 k K e w) =
      concatWordTransport31 k K (e.trans f) w := by
  cases e
  cases f
  rfl

private theorem cwt_d31 {p q : ℤ} (e : p = q) (w : Word k K A B p) :
    wordD31 k K (A:=A) (B:=B) q (concatWordTransport31 k K e w) =
      concatWordTransport31 k K (congrArg (fun n : ℤ => n+1) e) (wordD31 k K p w) := by
  cases e
  rfl

private theorem cwt_concat_left31 {p q q' : ℤ} (e : q = q')
    (y : Word k K B C q) (x : Word k K A B p) :
    concatWord31 k K p q' (concatWordTransport31 k K e y) x =
      concatWordTransport31 k K (congrArg (fun n : ℤ => p+n) e) (concatWord31 k K p q y x) := by
  cases e
  rfl

private theorem cwt_concat_right31 {p p' q : ℤ} (e : p = p')
    (y : Word k K B C q) (x : Word k K A B p) :
    concatWord31 k K p' q y (concatWordTransport31 k K e x) =
      concatWordTransport31 k K (congrArg (fun n : ℤ => n+q) e) (concatWord31 k K p q y x) := by
  cases e
  rfl

def coneWordComp31 {p q r : ℤ} (e : p+q = r)
    (y : Word k K B C q) (x : Word k K A B p) : Word k K A C r :=
  concatWordTransport31 k K e (concatWord31 k K p q y x)

theorem coneWordComp31_assoc {p q t s v r : ℤ}
    (e₁ : q+t=s) (e₂ : p+s=r) (e₃ : p+q=v) (e₄ : v+t=r)
    (z : Word k K C D t) (y : Word k K B C q) (x : Word k K A B p) :
    coneWordComp31 k K e₂ (coneWordComp31 k K e₁ z y) x =
      coneWordComp31 k K e₄ z (coneWordComp31 k K e₃ y x) := by
  unfold coneWordComp31
  rw [cwt_concat_left31 k K e₁, cwt_concat_right31 k K e₃]
  rw [concatWord31_assoc k K (A:=A) (B:=B) (C:=C) (D:=D) p q t z y x]
  simp only [cwt_trans31]

theorem coneWordComp31_d {p q r : ℤ} (e : p+q=r)
    (y : Word k K B C q) (x : Word k K A B p) :
    wordD31 k K (A:=A) (B:=C) r (coneWordComp31 k K e y x) =
      coneWordComp31 k K (show p+(q+1)=r+1 by omega) (wordD31 k K (A:=B) (B:=C) q y) x +
      degreeSign k q • coneWordComp31 k K (show (p+1)+q=r+1 by omega) y
        (wordD31 k K (A:=A) (B:=B) p x) := by
  unfold coneWordComp31
  rw [cwt_d31 k K, concatWord31_leibniz k K (A:=A) (B:=B) (C:=C) p q y x]
  rw [← cwt_cast31 k K (A:=A) (B:=C) (concatInternalLeftDegree31 p q),
    ← cwt_cast31 k K (A:=A) (B:=C) (concatInternalRightDegree31 p q)]
  simp only [map_add, map_smul, cwt_trans31]

theorem coneWordComp31_zero_left {p q r : ℤ} (e : p+q=r) (x : Word k K A B p) :
    coneWordComp31 k K (A:=A) (B:=B) (C:=C) e (0 : Word k K B C q) x = 0 := by
  unfold coneWordComp31
  rw [map_zero, LinearMap.zero_apply, map_zero]

theorem coneWordComp31_zero_right {p q r : ℤ} (e : p+q=r) (y : Word k K B C q) :
    coneWordComp31 k K (A:=A) (B:=B) (C:=C) e y (0 : Word k K A B p) = 0 := by
  unfold coneWordComp31
  rw [map_zero, map_zero]

theorem coneWordComp31_neg_left {p q r : ℤ} (e : p+q=r) (y : Word k K B C q) (x : Word k K A B p) :
    coneWordComp31 k K e (-y) x = -coneWordComp31 k K e y x := by
  unfold coneWordComp31
  rw [map_neg, LinearMap.neg_apply, map_neg]

theorem coneWordComp31_id_left {p : ℤ} (e : p+0=p) (x : Word k K A B p) :
    coneWordComp31 k K e (zeroWord k K (idHom B)) x = x :=
  concatWord31_id_left k K p x

theorem coneWordComp31_id_right {q : ℤ} (e : 0+q=q) (y : Word k K A B q) :
    coneWordComp31 k K e y (zeroWord k K (idHom A)) = y :=
  concatWord31_id_right k K q y

theorem coneWordComp31_comp0 (e : (0:ℤ)+0=0) (y : Word k K B C 0) (x : Word k K A B 0) :
    coneWordComp31 k K e y x = wordComp0_31 k K A B C y x := rfl

theorem coneWordComp31_zeroWords {p q r : ℤ} (e : p+q = r)
    (g : Homogeneous B C q) (f : Homogeneous A B p) :
    coneWordComp31 k K e (zeroWord k K g) (zeroWord k K f) =
      zeroWord k K (regrade e (compose g f)) := by
  cases e
  change concatWord31 k K (A:=A) (B:=B) (C:=C) p q
      (wordIn k K 0 q (ULift.up g)) (wordIn k K 0 p (ULift.up f)) = _
  rw [concatWord31_wordIn_wordIn k K (A:=A) (B:=B) (C:=C) p q 0 0 (ULift.up g) (ULift.up f),
    concatBlock31_zero k K (A:=A) (B:=B) (C:=C) p q 0 g (ULift.up f), postBlock31_zero_pure]
  exact congrArg (zeroWord k K) (regrade_refl_word (compose g f)).symm

theorem zeroWord31_d {p : ℤ} (f : Homogeneous A B p) :
    wordD31 k K (A:=A) (B:=B) p (zeroWord k K f) = zeroWord k K (delta p f) := by
  change wordD31 k K (A:=A) (B:=B) p (wordIn k K 0 p (ULift.up f)) =
    wordIn k K 0 (p+1) (ULift.up (delta p f))
  rw [wordD31_wordIn_zero k K (A:=A) (B:=B) p (ULift.up f)]
  rfl

theorem zeroWord31_zero {p : ℤ} :
    zeroWord k K (0 : Homogeneous A B p) = 0 := by
  change wordIn k K (A:=A) (B:=B) 0 p (0 : block k K A 0 B p) = 0
  exact map_zero _

theorem zeroWord31_neg {p : ℤ} (f : Homogeneous A B p) :
    zeroWord k K (-f) = -zeroWord k K f := by
  change wordIn k K (A:=A) (B:=B) 0 p (-(ULift.up f : block k K A 0 B p)) =
    -wordIn k K 0 p (ULift.up f)
  exact map_neg _ _

#print axioms coneWordComp31_assoc
#print axioms coneWordComp31_d
#print axioms coneWordComp31_zero_left
#print axioms coneWordComp31_zero_right
#print axioms coneWordComp31_neg_left
#print axioms coneWordComp31_id_left
#print axioms coneWordComp31_id_right
#print axioms coneWordComp31_comp0
#print axioms coneWordComp31_zeroWords
#print axioms zeroWord31_d
#print axioms zeroWord31_zero
#print axioms zeroWord31_neg
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
