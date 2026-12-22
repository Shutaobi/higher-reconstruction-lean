import HigherReconstruction.DiagonalBRTVBoundedQuotientInternalTwoCross

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private abbrev Z (A B : BoundedCoh R) (q : ℤ) := (block k K A 0 B q : Type (u+1))
private def shiftG {p q : ℤ} (h : p = q) : Z k K A B p →ₗ[k] Z k K A B q := by
  subst q
  exact LinearMap.id
private theorem outG (q r : ℤ) : (q+1-r)+1 = (q+1)+1-r := by omega
private theorem inG (q r : ℤ) : q+1-r = (q+1)+1-(r+1) := by omega

abbrev TailD (n : ℕ) :=
  ∀ (X : BoundedCoh R) (r : ℤ),
    (block k K A n X r : Type (u+1)) →ₗ[k] (block k K A n X (r+1) : Type (u+1))

def internalSucc (n : ℕ) (D : TailD k K (A:=A) n) (q : ℤ) :
    (block k K A (n+1) B q : Type (u+1)) →ₗ[k] (block k K A (n+1) B (q+1) : Type (u+1)) := by
  classical
  exact DirectSum.toModule k (OneIdx K) _ (fun i =>
    (layerIn k K (A:=A) (B:=B) n (q+1) i).comp
      (TensorProduct.map ((shiftG k K (outG q i.2)).comp
        (dZeroBlock k K (A:=i.1.val) (B:=B) (q+1-i.2))) LinearMap.id)
    + degreeSign k (q+1-i.2-1) •
      (layerIn k K (A:=A) (B:=B) n (q+1) (i.1,i.2+1)).comp
        (TensorProduct.map (shiftG k K (inG q i.2)) (D i.1.val i.2)))

private abbrev DDSlice (n : ℕ) (q : ℤ) (i : OneIdx K) :=
  Z k K i.1.val B (q+1-i.2) ⊗[k] (block k K A n i.1.val i.2 : Type (u+1))

private theorem shiftG_up {p r : ℤ} (e : p = r) (x : Homogeneous A B p) :
    shiftG k K e (ULift.up x) = ULift.up (regrade e x) := by
  subst r
  rfl

private theorem dZeroBlock_up_DD {p : ℤ} (x : Homogeneous A B p) :
    dZeroBlock k K p (ULift.up x) = ULift.up (delta p x) := rfl

theorem internalSucc_read (n : ℕ) (D : TailD k K (A:=A) n) (q : ℤ) (i : OneIdx K)
    (g : Homogeneous i.1.val B (q+1-i.2))
    (v : (block k K A n i.1.val i.2 : Type (u+1))) :
    internalSucc k K n D q (layerIn k K (A:=A) (B:=B) n q i (ULift.up g ⊗ₜ[k] v)) =
      layerIn k K (A:=A) (B:=B) n (q+1) i
        (ULift.up (regrade (outG q i.2) (delta (q+1-i.2) g)) ⊗ₜ[k] v) +
      degreeSign k (q+1-i.2-1) •
        layerIn k K (A:=A) (B:=B) n (q+1) (i.1,i.2+1)
          (ULift.up (regrade (inG q i.2) g) ⊗ₜ[k] D i.1.val i.2 v) := by
  classical
  let φ : (j : OneIdx K) → DDSlice k K (A:=A) (B:=B) n q j →ₗ[k]
      (block k K A (n+1) B (q+1) : Type (u+1)) := fun j =>
    (layerIn k K (A:=A) (B:=B) n (q+1) j).comp
      (TensorProduct.map ((shiftG k K (outG q j.2)).comp
        (dZeroBlock k K (A:=j.1.val) (B:=B) (q+1-j.2))) LinearMap.id)
    + degreeSign k (q+1-j.2-1) •
      (layerIn k K (A:=A) (B:=B) n (q+1) (j.1,j.2+1)).comp
        (TensorProduct.map (shiftG k K (inG q j.2)) (D j.1.val j.2))
  calc
    _ = φ i (ULift.up g ⊗ₜ[k] v) :=
      DirectSum.toModule_lof (R:=k) (M:=DDSlice k K (A:=A) (B:=B) n q)
        (φ:=φ) i (ULift.up g ⊗ₜ[k] v)
    _ = _ := by
      simp only [φ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        TensorProduct.map_tmul, LinearMap.id_apply, dZeroBlock_up_DD, shiftG_up]
#print axioms internalSucc
#print axioms internalSucc_read
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
