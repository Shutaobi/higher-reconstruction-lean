import HigherReconstruction.DiagonalBRTVCWBoundedInternal

/-! The arity-preserving square in the full native Chen--Wang carrier.
The two mixed inner terms have identical endpoint transports and
opposite signs; d_B^2 and the actual tensor d_A^2 are zero. This proves
only the square of the internal part, not the exterior mixed square. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedInternalSquare
open BoundedCoh (target target_eq castComponent)
open BoundedTheta (Carrier effectiveDegree)
open BoundedSourceTensor (sourceD sourceD_sq)
open BoundedInternal (internal internal_apply internalSign internalSign_exact postD preCast)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

abbrev Term0 (B : BoundedCoh R) (j : ℤ) := stage k (B.term j) 0

private def move (B : BoundedCoh R) {i j : ℤ} (h : i = j) : Term0 k B i →ₗ[k] Term0 k B j :=
  atZero k (castComponent B h)

private theorem move_comp (B : BoundedCoh R) {i j l : ℤ}
    (h : i = j) (h' : j = l) (x : Term0 k B i) :
    move k B h' (move k B h x) = move k B (h.trans h') x := by
  cases h
  cases h'
  rfl

private theorem source0D_move (B : BoundedCoh R) {i j : ℤ}
    (h : i = j) (x : Term0 k B i) :
    sourceD k B 0 j (move k B h x) =
      move k B (congrArg (fun z : ℤ => z+1) h) (sourceD k B 0 i x) := by
  cases h
  rfl

private theorem eff_succ (q : ℤ) (p : ℕ) : effectiveDegree (q+1) p = effectiveDegree q p + 1 := by
  cases p with
  | zero => rfl
  | succ p =>
    change (q+1) - (Int.ofNat (p+1)) = q - (Int.ofNat (p+1)) + 1
    omega

private theorem displayPost (q : ℤ) (p : ℕ) (i : ℤ) :
    target i (effectiveDegree q p) + 1 = target i (effectiveDegree (q+1) p) := by
  simp only [target_eq, eff_succ]
  omega

private theorem displayPre (q : ℤ) (p : ℕ) (i : ℤ) :
    target (i+1) (effectiveDegree q p) = target i (effectiveDegree (q+1) p) := by
  simp only [target_eq, eff_succ]
  omega

private theorem postD_read (B : BoundedCoh R) (q : ℤ) (p : ℕ) (i : ℤ)
    (x : Term0 k B (target i (effectiveDegree q p))) :
    postD k B q p i x =
      move k B (displayPost q p i) (sourceD k B 0 (target i (effectiveDegree q p)) x) := rfl

private theorem preCast_read (B : BoundedCoh R) (q : ℤ) (p : ℕ) (i : ℤ)
    (x : Term0 k B (target (i+1) (effectiveDegree q p))) :
    preCast k B q p i x = move k B (displayPre q p i) x := rfl

theorem post_square (B : BoundedCoh R) (q : ℤ) (p : ℕ) (i : ℤ)
    (x : Term0 k B (target i (effectiveDegree q p))) :
    postD k B (q+1) p i (postD k B q p i x) = 0 := by
  simp only [postD_read, source0D_move, sourceD_sq, map_zero]

theorem post_pre_same (B : BoundedCoh R) (q : ℤ) (p : ℕ) (i : ℤ)
    (x : Term0 k B (target (i+1) (effectiveDegree q p))) :
    postD k B (q+1) p i (preCast k B q p i x) =
      preCast k B (q+1) p i (postD k B q p (i+1) x) := by
  simp only [postD_read, preCast_read, source0D_move, move_comp]

theorem sign_succ (q : ℤ) (p : ℕ) : internalSign k (q+1) p = -internalSign k q p := by
  rw [internalSign_exact, internalSign_exact]
  by_cases h : (q + (p : ℤ)) % 2 = 0
  · have h' : ((q+1) + (p : ℤ)) % 2 ≠ 0 := by omega
    rw [if_neg h', if_pos h]
  · have h' : ((q+1) + (p : ℤ)) % 2 = 0 := by omega
    rw [if_pos h', if_neg h, neg_neg]

/-- On all arities and all input degrees of the actual carrier. -/
theorem internal_square (q : ℤ) (a : Carrier k A B q) :
    BoundedInternal.internal k (A:=A) (B:=B) (q+1) (BoundedInternal.internal k (A:=A) (B:=B) q a) = 0 := by
  funext p i
  apply LinearMap.ext
  intro x
  simp only [BoundedInternal.internal_apply, map_sub, map_smul, post_square, post_pre_same, sourceD_sq,
    map_zero, smul_zero, sub_zero, zero_sub, sign_succ, neg_smul, sub_self,
    Pi.zero_apply, LinearMap.zero_apply]

#print axioms post_square
#print axioms post_pre_same
#print axioms sign_succ
#print axioms internal_square
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedInternalSquare
end
