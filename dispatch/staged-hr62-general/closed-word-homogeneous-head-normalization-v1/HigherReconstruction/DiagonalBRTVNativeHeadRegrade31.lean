import HigherReconstruction.DiagonalBRTVBoundedHomUnit

/-! Degree changes used when a closed homogeneous perfect head is
converted into an ordinary chain arrow. All casts are casts between
degrees of the same native Hom and no sign is discarded. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R] {A B C D : BoundedCoh R}

theorem nativeHeadRegrade_self31 {p : ℤ} (e : p=p) (f : Homogeneous A B p) :
    regrade e f = f := by
  cases e
  funext i
  apply LinearMap.ext
  intro x
  rfl

theorem nativeHeadRegrade_trans31 {p q r : ℤ} (e : p=q) (v : q=r)
    (f : Homogeneous A B p) :
    regrade v (regrade e f) = regrade (e.trans v) f := by
  cases e
  cases v
  simp only [nativeHeadRegrade_self31]

theorem nativeHeadRegrade_zero31 {p q : ℤ} (e : p=q) :
    regrade e (0 : Homogeneous A B p) = 0 := by
  cases e
  exact nativeHeadRegrade_self31 rfl 0

theorem nativeHeadDelta_regrade31 {p q : ℤ} (e : p=q) (f : Homogeneous A B p) :
    delta q (regrade e f) = regrade (congrArg (fun n : ℤ => n+1) e) (delta p f) := by
  cases e
  simp only [nativeHeadRegrade_self31]

theorem nativeHeadRegrade_composeLeft31 {p q r : ℤ} (e : q=r)
    (g : Homogeneous B C q) (f : Homogeneous A B p) :
    compose (regrade e g) f = regrade (congrArg (fun n : ℤ => p+n) e) (compose g f) := by
  cases e
  simp only [nativeHeadRegrade_self31]

theorem nativeHeadRegrade_composeRight31 {p q r : ℤ} (e : p=r)
    (g : Homogeneous B C q) (f : Homogeneous A B p) :
    compose g (regrade e f) = regrade (congrArg (fun n : ℤ => n+q) e) (compose g f) := by
  cases e
  simp only [nativeHeadRegrade_self31]

theorem nativeHeadRegrade_assoc31 {p q r n : ℤ}
    (h : Homogeneous C D r) (g : Homogeneous B C q) (f : Homogeneous A B p)
    (el : (p+q)+r=n) (er : p+(q+r)=n) :
    regrade el (compose h (compose g f)) = regrade er (compose (compose h g) f) := by
  rw [compose_assoc,nativeHeadRegrade_trans31]

theorem nativeHeadCompose_zeroLeft31 {p q : ℤ} (f : Homogeneous A B p) :
    compose (0 : Homogeneous B C q) f = 0 := by
  funext i
  apply LinearMap.ext
  intro x
  simp only [compose_eval,Pi.zero_apply,LinearMap.zero_apply,map_zero]

theorem nativeHeadCompose_zeroRight31 {p q : ℤ} (g : Homogeneous B C q) :
    compose g (0 : Homogeneous A B p) = 0 := by
  funext i
  apply LinearMap.ext
  intro x
  simp only [compose_eval,Pi.zero_apply,LinearMap.zero_apply,map_zero]

#print axioms nativeHeadDelta_regrade31
#print axioms nativeHeadRegrade_assoc31
#print axioms nativeHeadCompose_zeroLeft31
#print axioms nativeHeadCompose_zeroRight31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
