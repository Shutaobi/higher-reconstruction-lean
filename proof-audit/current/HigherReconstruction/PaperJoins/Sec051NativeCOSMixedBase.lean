import HigherReconstruction.PeifferGoodCut
import HigherReconstruction.HHCOSPath

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace HigherReconstruction.ActualMixedDescentPC
universe u
open HHBarMap HHBarMap.DGSide HHPrimitive HHPrimitive.COS
section Descent
variable {k A B C : Type u} [Field k]
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
variable (U : Submodule k A) (V : Submodule k B) (W : Submodule k C)
  (f : A →ₗ[k] B →ₗ[k] C)

private def onRight (hr : ∀ a, ∀ b ∈ V, f a b ∈ W) (a : A) :
    (B ⧸ V) →ₗ[k] (C ⧸ W) :=
  V.liftQ (W.mkQ.comp (f a)) (by
    intro b hb
    change W.mkQ (f a b) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hr a b hb)

private def beforeLeft (hr : ∀ a, ∀ b ∈ V, f a b ∈ W) :
    A →ₗ[k] (B ⧸ V) →ₗ[k] (C ⧸ W) where
  toFun := onRight V W f hr
  map_add' a a' := by
    apply LinearMap.ext
    intro t
    obtain ⟨b, rfl⟩ := V.mkQ_surjective t
    change W.mkQ (f (a + a') b) = W.mkQ (f a b) + W.mkQ (f a' b)
    rw [map_add, LinearMap.add_apply, map_add]
  map_smul' c a := by
    apply LinearMap.ext
    intro t
    obtain ⟨b, rfl⟩ := V.mkQ_surjective t
    change W.mkQ (f (c • a) b) = c • W.mkQ (f a b)
    rw [map_smul, LinearMap.smul_apply, map_smul]

def descend (hl : ∀ a ∈ U, ∀ b, f a b ∈ W) (hr : ∀ a, ∀ b ∈ V, f a b ∈ W) :
    (A ⧸ U) →ₗ[k] (B ⧸ V) →ₗ[k] (C ⧸ W) :=
  U.liftQ (beforeLeft V W f hr) (by
    intro a ha
    apply LinearMap.ext
    intro t
    obtain ⟨b, rfl⟩ := V.mkQ_surjective t
    change W.mkQ (f a b) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hl a ha b)

theorem descend_mk (hl : ∀ a ∈ U, ∀ b, f a b ∈ W) (hr : ∀ a, ∀ b ∈ V, f a b ∈ W)
    (a : A) (b : B) : descend U V W f hl hr (U.mkQ a) (V.mkQ b) = W.mkQ (f a b) := rfl

end Descent


section Products
variable {k T : Type u} [Field k] [Ring T] [Algebra k T]
variable (w : ℤ → Submodule k T) (d : T →ₗ[k] T)

private theorem bd_iff {i : ℤ} (a : At.cycles (k:=k) (X:=T) w d i) :
    a ∈ At.boundaries (k:=k) (X:=T) w d i ↔ ∃ y ∈ w (i-1), d y = a.val := Iff.rfl

variable
  (mulW : ∀ {i j : ℤ} {x y : T}, x ∈ w i → y ∈ w j → x*y ∈ w (i+j))
  (closedRight : ∀ {i : ℤ} {x y : T}, x ∈ w i → d y = 0 → d (x*y) = d x*y)
  (degreeZero : ∀ {x : T}, x ∈ w 0 → ∀ y : T, d (x*y) = d x*y+x*d y)
  (degreeMinus : ∀ {x : T}, x ∈ w (-1) → ∀ y : T, d (x*y) = d x*y-x*d y)

private def leftCycle (a : At.cycles (k:=k) (X:=T) w d 0) (z : At.cycles (k:=k) (X:=T) w d (-1)) : At.cycles (k:=k) (X:=T) w d (-1) :=
  ⟨a.val*z.val, ⟨by
    simpa only [zero_add] using (mulW a.property.1 z.property.1), by
    change d (a.val*z.val) = 0
    rw [closedRight a.property.1 z.property.2, show d a.val = 0 from a.property.2, zero_mul]⟩⟩

private def rightCycle (a : At.cycles (k:=k) (X:=T) w d 0) (z : At.cycles (k:=k) (X:=T) w d (-1)) : At.cycles (k:=k) (X:=T) w d (-1) :=
  ⟨z.val*a.val, ⟨by
    simpa only [add_zero] using (mulW z.property.1 a.property.1), by
    change d (z.val*a.val) = 0
    rw [closedRight z.property.1 a.property.2, show d z.val = 0 from z.property.2, zero_mul]⟩⟩

private def lcycle : At.cycles (k:=k) (X:=T) w d 0 →ₗ[k] At.cycles (k:=k) (X:=T) w d (-1) →ₗ[k] At.cycles (k:=k) (X:=T) w d (-1) :=
  LinearMap.mk₂ k (leftCycle w d mulW closedRight)
    (fun a b z => Subtype.ext (add_mul a.val b.val z.val))
    (fun c a z => Subtype.ext (smul_mul_assoc c a.val z.val))
    (fun a z t => Subtype.ext (mul_add a.val z.val t.val))
    (fun c a z => Subtype.ext (mul_smul_comm c a.val z.val))

private def rcycle : At.cycles (k:=k) (X:=T) w d 0 →ₗ[k] At.cycles (k:=k) (X:=T) w d (-1) →ₗ[k] At.cycles (k:=k) (X:=T) w d (-1) :=
  LinearMap.mk₂ k (rightCycle w d mulW closedRight)
    (fun a b z => Subtype.ext (mul_add z.val a.val b.val))
    (fun c a z => Subtype.ext (mul_smul_comm c z.val a.val))
    (fun a z t => Subtype.ext (add_mul z.val t.val a.val))
    (fun c a z => Subtype.ext (smul_mul_assoc c z.val a.val))

def leftProduct : At.H (k:=k) (X:=T) w d 0 →ₗ[k] At.H (k:=k) (X:=T) w d (-1) →ₗ[k] At.H (k:=k) (X:=T) w d (-1) :=
  descend (At.boundaries (k:=k) (X:=T) w d 0) (At.boundaries (k:=k) (X:=T) w d (-1)) (At.boundaries (k:=k) (X:=T) w d (-1))
    (lcycle w d mulW closedRight)
    (by
      intro a ha z
      obtain ⟨u, hu, hdu⟩ := (bd_iff w d a).mp ha
      change u ∈ w (-1) at hu
      apply (bd_iff w d _).mpr
      refine ⟨u*z.val, ?_, ?_⟩
      · change u*z.val ∈ w ((-1:ℤ)+(-1))
        exact mulW hu z.property.1
      · change d (u*z.val) = a.val*z.val
        rw [closedRight hu z.property.2, hdu])
    (by
      intro a z hz
      obtain ⟨u, hu, hdu⟩ := (bd_iff w d z).mp hz
      apply (bd_iff w d _).mpr
      refine ⟨a.val*u, ?_, ?_⟩
      · simpa only [zero_add] using (mulW a.property.1 hu)
      · change d (a.val*u) = a.val*z.val
        rw [degreeZero a.property.1 u, show d a.val = 0 from a.property.2,
          zero_mul, zero_add, hdu])

def rightProduct : At.H (k:=k) (X:=T) w d 0 →ₗ[k] At.H (k:=k) (X:=T) w d (-1) →ₗ[k] At.H (k:=k) (X:=T) w d (-1) :=
  descend (At.boundaries (k:=k) (X:=T) w d 0) (At.boundaries (k:=k) (X:=T) w d (-1)) (At.boundaries (k:=k) (X:=T) w d (-1))
    (rcycle w d mulW closedRight)
    (by
      intro a ha z
      obtain ⟨u, hu, hdu⟩ := (bd_iff w d a).mp ha
      change u ∈ w (-1) at hu
      apply (bd_iff w d _).mpr
      refine ⟨-(z.val*u), ?_, ?_⟩
      · apply (w _).neg_mem
        change z.val*u ∈ w ((-1:ℤ)+(-1))
        exact mulW z.property.1 hu
      · change d (-(z.val*u)) = z.val*a.val
        rw [map_neg, degreeMinus z.property.1 u, show d z.val = 0 from z.property.2,
          zero_mul, zero_sub, neg_neg, hdu])
    (by
      intro a z hz
      obtain ⟨u, hu, hdu⟩ := (bd_iff w d z).mp hz
      apply (bd_iff w d _).mpr
      refine ⟨u*a.val, ?_, ?_⟩
      · simpa only [add_zero] using (mulW hu a.property.1)
      · change d (u*a.val) = z.val*a.val
        rw [closedRight hu a.property.2, hdu])

theorem leftProduct_mk (a : At.cycles (k:=k) (X:=T) w d 0) (z : At.cycles (k:=k) (X:=T) w d (-1)) :
    leftProduct w d mulW closedRight degreeZero
      ((At.boundaries (k:=k) (X:=T) w d 0).mkQ a) ((At.boundaries (k:=k) (X:=T) w d (-1)).mkQ z) =
      (At.boundaries (k:=k) (X:=T) w d (-1)).mkQ (leftCycle w d mulW closedRight a z) := rfl

theorem rightProduct_mk (a : At.cycles (k:=k) (X:=T) w d 0) (z : At.cycles (k:=k) (X:=T) w d (-1)) :
    rightProduct w d mulW closedRight degreeMinus
      ((At.boundaries (k:=k) (X:=T) w d 0).mkQ a) ((At.boundaries (k:=k) (X:=T) w d (-1)).mkQ z) =
      (At.boundaries (k:=k) (X:=T) w d (-1)).mkQ (rightCycle w d mulW closedRight a z) := rfl

theorem mixed_commutes (a b : At.H (k:=k) (X:=T) w d 0) (z : At.H (k:=k) (X:=T) w d (-1)) :
    leftProduct w d mulW closedRight degreeZero a (rightProduct w d mulW closedRight degreeMinus b z) =
      rightProduct w d mulW closedRight degreeMinus b (leftProduct w d mulW closedRight degreeZero a z) := by
  obtain ⟨u,rfl⟩ := (At.boundaries (k:=k) (X:=T) w d 0).mkQ_surjective a
  obtain ⟨v,rfl⟩ := (At.boundaries (k:=k) (X:=T) w d 0).mkQ_surjective b
  obtain ⟨t,rfl⟩ := (At.boundaries (k:=k) (X:=T) w d (-1)).mkQ_surjective z
  change (At.boundaries (k:=k) (X:=T) w d (-1)).mkQ (leftCycle w d mulW closedRight u
    (rightCycle w d mulW closedRight v t)) = (At.boundaries (k:=k) (X:=T) w d (-1)).mkQ
      (rightCycle w d mulW closedRight v (leftCycle w d mulW closedRight u t))
  exact congrArg ((At.boundaries (k:=k) (X:=T) w d (-1)).mkQ)
    (Subtype.ext (mul_assoc u.val t.val v.val).symm)

theorem left_comp_on (a b c : At.cycles (k:=k) (X:=T) w d 0) (h : c.val=a.val*b.val) (z : At.H (k:=k) (X:=T) w d (-1)) :
    leftProduct w d mulW closedRight degreeZero ((At.boundaries (k:=k) (X:=T) w d 0).mkQ c) z =
      leftProduct w d mulW closedRight degreeZero ((At.boundaries (k:=k) (X:=T) w d 0).mkQ a)
        (leftProduct w d mulW closedRight degreeZero ((At.boundaries (k:=k) (X:=T) w d 0).mkQ b) z) := by
  obtain ⟨t,rfl⟩ := (At.boundaries (k:=k) (X:=T) w d (-1)).mkQ_surjective z
  change (At.boundaries (k:=k) (X:=T) w d (-1)).mkQ (leftCycle w d mulW closedRight c t) =
    (At.boundaries (k:=k) (X:=T) w d (-1)).mkQ (leftCycle w d mulW closedRight a (leftCycle w d mulW closedRight b t))
  apply congrArg ((At.boundaries (k:=k) (X:=T) w d (-1)).mkQ)
  apply Subtype.ext
  change c.val*t.val=a.val*(b.val*t.val)
  rw [h, mul_assoc]

theorem right_comp_on (a b c : At.cycles (k:=k) (X:=T) w d 0) (h : c.val=a.val*b.val) (z : At.H (k:=k) (X:=T) w d (-1)) :
    rightProduct w d mulW closedRight degreeMinus ((At.boundaries (k:=k) (X:=T) w d 0).mkQ c) z =
      rightProduct w d mulW closedRight degreeMinus ((At.boundaries (k:=k) (X:=T) w d 0).mkQ b)
        (rightProduct w d mulW closedRight degreeMinus ((At.boundaries (k:=k) (X:=T) w d 0).mkQ a) z) := by
  obtain ⟨t,rfl⟩ := (At.boundaries (k:=k) (X:=T) w d (-1)).mkQ_surjective z
  change (At.boundaries (k:=k) (X:=T) w d (-1)).mkQ (rightCycle w d mulW closedRight c t) =
    (At.boundaries (k:=k) (X:=T) w d (-1)).mkQ (rightCycle w d mulW closedRight b (rightCycle w d mulW closedRight a t))
  apply congrArg ((At.boundaries (k:=k) (X:=T) w d (-1)).mkQ)
  apply Subtype.ext
  change t.val*c.val=(t.val*a.val)*b.val
  rw [h, mul_assoc]

end Products

section SameModel
variable {k T : Type u} [Field k] [Ring T] [Algebra k T]
variable (X : GoodDGCut.Model k T)

def toAtCycle (i : ℤ) (z : X.rawZ i) : At.cycles (k:=k) (X:=T) X.gr.C X.gr.d i :=
  ⟨z.val, z.property.1, X.rawZ_closed z⟩

def fromAtCycle (i : ℤ) (z : At.cycles (k:=k) (X:=T) X.gr.C X.gr.d i) : X.rawZ i :=
  ⟨z.val, z.property.1, Submodule.mem_top, (Submodule.mem_bot k).mpr z.property.2⟩

private theorem goodMul {i j : ℤ} {x y : T} (hx : x ∈ X.gr.C i) (hy : y ∈ X.gr.C j) :
    x*y ∈ X.gr.C (i+j) := by
  apply X.mulC
  · exact hx
  · exact hy

private theorem dClosed {i : ℤ} {x y : T} (hx : x ∈ X.gr.C i) (hy : X.gr.d y = 0) :
    X.gr.d (x*y) = X.gr.d x*y := by
  rw [X.leibniz hx y, hy, mul_zero, smul_zero, add_zero]

private theorem dZero {x : T} (hx : x ∈ X.gr.C 0) (y : T) :
    X.gr.d (x*y) = X.gr.d x*y+x*X.gr.d y := by
  have h := X.leibniz hx y
  change X.gr.d (x*y) = X.gr.d x*y+(-1:k)^(0:ℕ) • (x*X.gr.d y) at h
  simpa only [pow_zero, one_smul] using h

private theorem dMinus {x : T} (hx : x ∈ X.gr.C (-1)) (y : T) :
    X.gr.d (x*y) = X.gr.d x*y-x*X.gr.d y := by
  have h := X.leibniz hx y
  change X.gr.d (x*y) = X.gr.d x*y+(-1:k)^(1:ℕ) • (x*X.gr.d y) at h
  simpa only [pow_one, neg_one_smul, sub_eq_add_neg] using h

def sameLeft : At.H (k:=k) (X:=T) X.gr.C X.gr.d 0 →ₗ[k] At.H (k:=k) (X:=T) X.gr.C X.gr.d (-1) →ₗ[k]
    At.H (k:=k) (X:=T) X.gr.C X.gr.d (-1) := leftProduct X.gr.C X.gr.d (goodMul X) (dClosed X) (dZero X)

def sameRight : At.H (k:=k) (X:=T) X.gr.C X.gr.d 0 →ₗ[k] At.H (k:=k) (X:=T) X.gr.C X.gr.d (-1) →ₗ[k]
    At.H (k:=k) (X:=T) X.gr.C X.gr.d (-1) := rightProduct X.gr.C X.gr.d (goodMul X) (dClosed X) (dMinus X)

def leftRaw (a : X.rawZ 0) (z : X.rawZ (-1)) : X.rawZ (-1) :=
  fromAtCycle X (-1) (leftCycle X.gr.C X.gr.d (goodMul X) (dClosed X)
    (toAtCycle X 0 a) (toAtCycle X (-1) z))

def rightRaw (a : X.rawZ 0) (z : X.rawZ (-1)) : X.rawZ (-1) :=
  fromAtCycle X (-1) (rightCycle X.gr.C X.gr.d (goodMul X) (dClosed X)
    (toAtCycle X 0 a) (toAtCycle X (-1) z))

theorem leftRaw_val (a : X.rawZ 0) (z : X.rawZ (-1)) :
    (leftRaw X a z).val = a.val*z.val := by
  change (leftCycle X.gr.C X.gr.d (goodMul X) (dClosed X)
    (toAtCycle X 0 a) (toAtCycle X (-1) z)).val = _
  change (toAtCycle X 0 a).val*(toAtCycle X (-1) z).val = a.val*z.val
  rfl

theorem rightRaw_val (a : X.rawZ 0) (z : X.rawZ (-1)) :
    (rightRaw X a z).val = z.val*a.val := by
  change (rightCycle X.gr.C X.gr.d (goodMul X) (dClosed X)
    (toAtCycle X 0 a) (toAtCycle X (-1) z)).val = _
  change (toAtCycle X (-1) z).val*(toAtCycle X 0 a).val = z.val*a.val
  rfl

def nativeClass (i : ℤ) (z : X.rawZ i) : At.H (k:=k) (X:=T) X.gr.C X.gr.d i :=
  (At.boundaries (k:=k) (X:=T) X.gr.C X.gr.d i).mkQ (toAtCycle X i z)

theorem sameLeft_mk (a : X.rawZ 0) (z : X.rawZ (-1)) :
    sameLeft X (nativeClass X 0 a) (nativeClass X (-1) z) =
      nativeClass X (-1) (leftRaw X a z) := by
  change (At.boundaries (k:=k) (X:=T) X.gr.C X.gr.d (-1)).mkQ
    (leftCycle X.gr.C X.gr.d (goodMul X) (dClosed X) (toAtCycle X 0 a) (toAtCycle X (-1) z)) =
      (At.boundaries (k:=k) (X:=T) X.gr.C X.gr.d (-1)).mkQ (toAtCycle X (-1) (leftRaw X a z))
  exact congrArg ((At.boundaries (k:=k) (X:=T) X.gr.C X.gr.d (-1)).mkQ)
    (Subtype.ext (leftRaw_val X a z).symm)

theorem sameRight_mk (a : X.rawZ 0) (z : X.rawZ (-1)) :
    sameRight X (nativeClass X 0 a) (nativeClass X (-1) z) =
      nativeClass X (-1) (rightRaw X a z) := by
  change (At.boundaries (k:=k) (X:=T) X.gr.C X.gr.d (-1)).mkQ
    (rightCycle X.gr.C X.gr.d (goodMul X) (dClosed X) (toAtCycle X 0 a) (toAtCycle X (-1) z)) =
      (At.boundaries (k:=k) (X:=T) X.gr.C X.gr.d (-1)).mkQ (toAtCycle X (-1) (rightRaw X a z))
  exact congrArg ((At.boundaries (k:=k) (X:=T) X.gr.C X.gr.d (-1)).mkQ)
    (Subtype.ext (rightRaw_val X a z).symm)

theorem actualFragment_left (a : X.rawZ 0) (z : X.rawZ (-1)) :
    (X.zMinus (leftRaw X a z)).val = X.fragment.act.L (X.z₀ a) (X.zMinus z).val := by
  apply Subtype.ext
  change (leftRaw X a z).val = (X.z₀ a).val*(X.zMinus z).val.val
  exact leftRaw_val X a z

theorem actualFragment_right (a : X.rawZ 0) (z : X.rawZ (-1)) :
    (X.zMinus (rightRaw X a z)).val = X.fragment.act.R (X.z₀ a) (X.zMinus z).val := by
  apply Subtype.ext
  change (rightRaw X a z).val = (X.zMinus z).val.val*(X.z₀ a).val
  exact rightRaw_val X a z

theorem actualHminusCoord_left (a : X.rawZ 0) (z : X.rawZ (-1)) :
    ∃ t : X.fragment.Z, t.val = X.fragment.act.L (X.z₀ a) (X.zMinus z).val ∧
      X.hMinusCoord ((X.win.Bd (-1)).mkQ (leftRaw X a z)) = X.fragment.classOf t :=
  ⟨X.zMinus (leftRaw X a z), actualFragment_left X a z, X.hMinusCoord_mk _⟩

theorem actualHminusCoord_right (a : X.rawZ 0) (z : X.rawZ (-1)) :
    ∃ t : X.fragment.Z, t.val = X.fragment.act.R (X.z₀ a) (X.zMinus z).val ∧
      X.hMinusCoord ((X.win.Bd (-1)).mkQ (rightRaw X a z)) = X.fragment.classOf t :=
  ⟨X.zMinus (rightRaw X a z), actualFragment_right X a z, X.hMinusCoord_mk _⟩

end SameModel

section COSProducts
variable {k : Type u} [Field k] (D : HHPrimitive.COS.AlgebraDG k)

private theorem cosMul {i j : ℤ} {x y : D.T} (hx : x ∈ D.W i) (hy : y ∈ D.W j) :
    x*y ∈ D.W (i+j) := by
  exact D.valid.product hx hy

private theorem cosClosed {i : ℤ} {x y : D.T} (hx : x ∈ D.W i) (hy : D.d y=0) :
    D.d (x*y) = D.d x*y := by
  rw [D.valid.leibniz hx y, hy, mul_zero, smul_zero, add_zero]

private theorem cosZero {x : D.T} (hx : x ∈ D.W 0) (y : D.T) :
    D.d (x*y) = D.d x*y+x*D.d y := by
  have h := D.valid.leibniz hx y
  change D.d (x*y) = D.d x*y+(1:k) • (x*D.d y) at h
  simpa only [one_smul] using h

private theorem cosMinus {x : D.T} (hx : x ∈ D.W (-1)) (y : D.T) :
    D.d (x*y) = D.d x*y-x*D.d y := by
  have h := D.valid.leibniz hx y
  change D.d (x*y) = D.d x*y+(-1:k) • (x*D.d y) at h
  simpa only [neg_one_smul, sub_eq_add_neg] using h

def cosLeft : HHPrimitive.COS.H D 0 →ₗ[k] HHPrimitive.COS.H D (-1) →ₗ[k]
    HHPrimitive.COS.H D (-1) :=
  leftProduct D.W D.d (cosMul D) (cosClosed D) (cosZero D)

def cosRight : HHPrimitive.COS.H D 0 →ₗ[k] HHPrimitive.COS.H D (-1) →ₗ[k]
    HHPrimitive.COS.H D (-1) :=
  rightProduct D.W D.d (cosMul D) (cosClosed D) (cosMinus D)

theorem cosLeft_on_original (a : At.cycles (k:=k) (X:=D.T) D.W D.d 0) (z t : At.cycles (k:=k) (X:=D.T) D.W D.d (-1))
    (ht : t.val=a.val*z.val) :
    cosLeft D ((At.boundaries (k:=k) (X:=D.T) D.W D.d 0).mkQ a) ((At.boundaries (k:=k) (X:=D.T) D.W D.d (-1)).mkQ z) =
      (At.boundaries (k:=k) (X:=D.T) D.W D.d (-1)).mkQ t :=
  congrArg ((At.boundaries (k:=k) (X:=D.T) D.W D.d (-1)).mkQ)
    (show leftCycle D.W D.d (cosMul D) (cosClosed D) a z=t from Subtype.ext ht.symm)

theorem cosRight_on_original (a : At.cycles (k:=k) (X:=D.T) D.W D.d 0) (z t : At.cycles (k:=k) (X:=D.T) D.W D.d (-1))
    (ht : t.val=z.val*a.val) :
    cosRight D ((At.boundaries (k:=k) (X:=D.T) D.W D.d 0).mkQ a) ((At.boundaries (k:=k) (X:=D.T) D.W D.d (-1)).mkQ z) =
      (At.boundaries (k:=k) (X:=D.T) D.W D.d (-1)).mkQ t :=
  congrArg ((At.boundaries (k:=k) (X:=D.T) D.W D.d (-1)).mkQ)
    (show rightCycle D.W D.d (cosMul D) (cosClosed D) a z=t from Subtype.ext ht.symm)

theorem cosLeftRight_commute (a b : HHPrimitive.COS.H D 0) (z : HHPrimitive.COS.H D (-1)) :
    cosLeft D a (cosRight D b z) = cosRight D b (cosLeft D a z) :=
  mixed_commutes D.W D.d (cosMul D) (cosClosed D) (cosZero D) (cosMinus D) a b z

end COSProducts

end HigherReconstruction.ActualMixedDescentPC

#print axioms HigherReconstruction.ActualMixedDescentPC.cosLeft_on_original

#print axioms HigherReconstruction.ActualMixedDescentPC.cosRight_on_original

#print axioms HigherReconstruction.ActualMixedDescentPC.cosLeftRight_commute

#print axioms HigherReconstruction.ActualMixedDescentPC.actualHminusCoord_left

#print axioms HigherReconstruction.ActualMixedDescentPC.actualHminusCoord_right
