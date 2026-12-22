import HigherReconstruction.DiagonalBRTVBoundedQuotientOuterMergeTwo

/-!
# Length-preserving internal differential on the actual length-two block
For g ε_Y v, differentiate g or apply the checked internalOne to the
entire tail v with the true prefix sign (-1)^(deg(g)-1).
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient

open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

private abbrev Z (A B : BoundedCoh R) (q : ℤ) := (block k K A 0 B q : Type (u+1))
private abbrev TwoSlice (q : ℤ) (i : OneIdx K) :=
  Z k K i.1.val B (q+1-i.2) ⊗[k] (block k K A 1 i.1.val i.2 : Type (u+1))
private abbrev Pos (q : ℤ) := (block k K A 2 B q : Type (u+1))

private theorem outIdx (q r : ℤ) : (q+1-r)+1 = (q+1)+1-r := by omega
private theorem inIdx (q r : ℤ) : q+1-r = (q+1)+1-(r+1) := by omega

private def shiftInternal {p q : ℤ} (h : p = q) : Z k K A B p →ₗ[k] Z k K A B q := by
  subst q
  exact LinearMap.id

private theorem shiftInternal_up {p q : ℤ} (h : p = q) (g : Homogeneous A B p) :
    shiftInternal k K h (ULift.up g) = ULift.up (regrade h g) := by
  subst q
  rfl

private theorem dZeroBlock_up {p : ℤ} (g : Homogeneous A B p) :
    dZeroBlock k K p (ULift.up g) = ULift.up (delta p g) := rfl

def internalTwoOuter (q : ℤ) (i : OneIdx K) :
    TwoSlice k K (A:=A) (B:=B) q i →ₗ[k] Pos k K (A:=A) (B:=B) (q+1) :=
  (layerIn k K 1 (q+1) i).comp
    (TensorProduct.map ((shiftInternal k K (outIdx q i.2)).comp
      (dZeroBlock k K (A:=i.1.val) (B:=B) (q+1-i.2))) LinearMap.id)

def internalTwoInner (q : ℤ) (i : OneIdx K) :
    TwoSlice k K (A:=A) (B:=B) q i →ₗ[k] Pos k K (A:=A) (B:=B) (q+1) :=
  degreeSign k (q+1-i.2-1) •
    (layerIn k K 1 (q+1) (i.1,i.2+1)).comp
      (TensorProduct.map (shiftInternal k K (inIdx q i.2))
        (internalOne k K (A:=A) (B:=i.1.val) i.2))

def internalTwo (q : ℤ) :
    Pos k K (A:=A) (B:=B) q →ₗ[k] Pos k K (A:=A) (B:=B) (q+1) := by
  classical
  exact DirectSum.toModule k (OneIdx K) _
    (fun i => internalTwoOuter k K (A:=A) (B:=B) q i + internalTwoInner k K (A:=A) (B:=B) q i)

theorem internalTwo_read (q : ℤ) (i : OneIdx K) (g : Homogeneous i.1.val B (q+1-i.2))
    (v : (block k K A 1 i.1.val i.2 : Type (u+1))) :
    internalTwo k K q (layerIn k K 1 q i (ULift.up g ⊗ₜ[k] v)) =
      layerIn k K 1 (q+1) i
        (ULift.up (regrade (outIdx q i.2) (delta (q+1-i.2) g)) ⊗ₜ[k] v) +
      degreeSign k (q+1-i.2-1) •
        layerIn k K 1 (q+1) (i.1,i.2+1)
          (ULift.up (regrade (inIdx q i.2) g) ⊗ₜ[k] internalOne k K i.2 v) := by
  classical
  let φ : (j : OneIdx K) → TwoSlice k K (A:=A) (B:=B) q j →ₗ[k] Pos k K (A:=A) (B:=B) (q+1) :=
    fun j => internalTwoOuter k K (A:=A) (B:=B) q j + internalTwoInner k K (A:=A) (B:=B) q j
  calc
    _ = φ i (ULift.up g ⊗ₜ[k] v) :=
      DirectSum.toModule_lof (R:=k) (M:=TwoSlice k K (A:=A) (B:=B) q)
        (φ:=φ) i (ULift.up g ⊗ₜ[k] v)
    _ = _ := by
      rw [show φ i = internalTwoOuter k K (A:=A) (B:=B) q i +
        internalTwoInner k K (A:=A) (B:=B) q i from rfl, LinearMap.add_apply]
      simp only [internalTwoOuter, internalTwoInner, LinearMap.smul_apply, LinearMap.comp_apply,
        TensorProduct.map_tmul, LinearMap.id_apply, dZeroBlock_up, shiftInternal_up]

#print axioms internalTwo
#print axioms internalTwo_read

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
