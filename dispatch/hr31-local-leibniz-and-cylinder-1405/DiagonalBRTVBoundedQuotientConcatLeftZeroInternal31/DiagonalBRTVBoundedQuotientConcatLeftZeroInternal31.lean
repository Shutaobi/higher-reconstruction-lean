import HigherReconstruction.DiagonalBRTVBoundedQuotientConcatLeftZeroInternalPure31

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B C : BoundedCoh R}

private theorem leftZeroInternalZeroRead31 {p : ℤ} (h : Homogeneous A C p) :
    internalN k K A 0 C p (ULift.up h) = ULift.up (delta p h) := rfl

private theorem leftZeroInternalTransportUp31 {p q : ℤ} (e : p = q) (h : Homogeneous A C p) :
    concatBlockTransport31 k K (A:=A) (B:=C) (rfl : (0:ℕ)=0) e (ULift.up h) =
      ULift.up (regrade e h) := by
  cases e
  exact congrArg ULift.up (regrade_refl_word h).symm

theorem leftZeroInternal31 {q : ℤ} (g : Homogeneous B C q) (n : ℕ) (p : ℤ)
    (y : (block k K A n B p : Type (u+1))) :
    internalN k K A n C (p+q) (postBlock31 k K (A:=A) g p n y) =
      concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n=n) (leftZeroOutDegree31 p q)
        (postBlock31 k K (A:=A) (delta q g) p n y) +
      degreeSign k q • concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n=n) (leftZeroInDegree31 p q)
        (postBlock31 k K (A:=A) g (p+1) n (internalN k K A n B p y)) := by
  classical
  cases n with
  | zero =>
    cases y with
    | up h =>
      simp only [leftZeroInternalZeroRead31, postBlock31_zero_pure, leftZeroInternalTransportUp31]
      change (ULift.up (delta (p+q) (compose g h)) : block k K A 0 C ((p+q)+1)) =
        ULift.up (regrade (leftZeroOutDegree31 p q) (compose (delta q g) h) +
          algebraMap k R (degreeSign k q) • regrade (leftZeroInDegree31 p q) (compose g (delta p h)))
      rw [algebraMap_degreeSign_word k (R:=R) q]
      exact congrArg ULift.up (delta_compose g h)
  | succ n =>
    let L := (internalN k K A (n+1) C (p+q)).comp (postBlock31 k K (A:=A) g p (n+1))
    let Do := (concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (leftZeroOutDegree31 p q)).comp
      (postBlock31 k K (A:=A) (delta q g) p (n+1))
    let Di := (concatBlockTransport31 k K (A:=A) (B:=C) (rfl : n+1=n+1) (leftZeroInDegree31 p q)).comp
      ((postBlock31 k K (A:=A) g (p+1) (n+1)).comp (internalN k K A (n+1) B p))
    have eq : L = Do + degreeSign k q • Di := by
      apply DirectSum.linearMap_ext (R:=k)
        (M:=fun i : OneIdx K => (block k K i.1.val 0 B (p+1-i.2) : Type (u+1)) ⊗[k]
          (block k K A n i.1.val i.2 : Type (u+1)))
      intro i
      apply TensorProduct.ext'
      intro w v
      rcases i with ⟨X,r⟩
      cases w with
      | up h => exact leftZeroInternal31_succ_pure k K g n p r X h v
    exact LinearMap.congr_fun eq y

#print axioms leftZeroInternal31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
