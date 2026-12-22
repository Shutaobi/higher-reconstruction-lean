import HigherReconstruction.DiagonalBRTVTest

/-! The real outgoing complex of a two-term cone. At degree p the
rows are a cochain in degree p+1 on Y and one in degree p on X.
The shift is kept explicit, so no equality of distinct cochains is
used to package the differential. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalTower DiagonalWeights
universe u v
variable {k : Type u} [Field k] {A B : Cochain.{u,v} k}

def actualNativeOutgoingTwistLin31 (k : Type u) [Field k] {M : Type v}
    [AddCommGroup M] [Module k M] (p : ℤ) : M →ₗ[k] M :=
  if p%2=0 then LinearMap.id else -LinearMap.id

theorem actualNativeOutgoingTwistLin_read31 {M : Type v} [AddCommGroup M] [Module k M]
    (p : ℤ) (x : M) : actualNativeOutgoingTwistLin31 k p x = twist p x := by
  by_cases h : p%2=0 <;> simp [actualNativeOutgoingTwistLin31,twist,h]

private theorem nativeOutgoing_twist_succ31 {M : Type v} [AddCommGroup M]
    (p : ℤ) (x : M) : twist (p+1) x = -twist p x := by
  by_cases h : p%2=0
  · have h' : (p+1)%2≠0 := by omega
    simp [twist,h,h']
  · have h' : (p+1)%2=0 := by omega
    simp [twist,h,h']

private theorem nativeOutgoing_twist_map31 {M N : Type v}
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    (f : M →ₗ[k] N) (p : ℤ) (x : M) : f (twist p x) = twist p (f x) := by
  by_cases h : p%2=0 <;> simp [twist,h]

def actualNativeStepGradeCochain31 (A : Cochain.{u,v} k) : Cochain.{u,v} k where
  X p := A.X (p+1)
  group _ := inferInstance
  module _ := inferInstance
  d p := A.d (p+1)
  dd p x := A.dd (p+1) x

def actualNativeOutgoingPair31 (f : Chain A B) : Cochain.{u,v} k where
  X p := A.X (p+1) × B.X p
  group _ := inferInstance
  module _ := inferInstance
  d p := ((A.d (p+1)).comp (LinearMap.fst _ _ _)).prod
    (((B.d p).comp (LinearMap.snd _ _ _)) -
      ((actualNativeOutgoingTwistLin31 k (p+1)).comp ((f.app (p+1)).comp (LinearMap.fst _ _ _))))
  dd p x := by
    apply Prod.ext
    · exact A.dd (p+1) x.1
    · change B.d (p+1) (B.d p x.2-actualNativeOutgoingTwistLin31 k (p+1) (f.app (p+1) x.1)) -
          actualNativeOutgoingTwistLin31 k (p+1+1) (f.app (p+1+1) (A.d (p+1) x.1)) = 0
      rw [map_sub,B.dd,actualNativeOutgoingTwistLin_read31,actualNativeOutgoingTwistLin_read31,
        nativeOutgoing_twist_map31,f.comm]
      rw [nativeOutgoing_twist_succ31 (p+1) (f.app (p+1+1) (A.d (p+1) x.1)),
        zero_sub,sub_neg_eq_add,neg_add_cancel]

theorem actualNativeOutgoingPair_d31 (f : Chain A B) (p : ℤ) (x : (actualNativeOutgoingPair31 f).X p) :
    (actualNativeOutgoingPair31 f).d p x =
      (A.d (p+1) x.1,B.d p x.2-twist (p+1) (f.app (p+1) x.1)) := by
  apply Prod.ext
  · rfl
  · change B.d p x.2 - actualNativeOutgoingTwistLin31 k (p+1) (f.app (p+1) x.1) =
      B.d p x.2 - twist (p+1) (f.app (p+1) x.1)
    rw [actualNativeOutgoingTwistLin_read31]

#print axioms actualNativeStepGradeCochain31
#print axioms actualNativeOutgoingPair31
#print axioms actualNativeOutgoingPair_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
