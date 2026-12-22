import HigherReconstruction.DiagonalBRTVBoundedHomUnit

/-! Regrading applies only propositional equality of the existing
integer index, and commutes with the genuine homogeneous operations.
These lemmas do not change the carrier, sign convention or differential. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {S : Type u} [CommRing S]
variable {A B C : BoundedCoh S}

theorem actualRegrade_self31 {q : ℤ} (e : q=q) (f : Homogeneous A B q) :
    regrade e f = f := by
  cases e
  funext i
  apply LinearMap.ext
  intro x
  rfl

theorem actualRegrade_trans31 {q r s : ℤ} (e : q=r) (d : r=s) (f : Homogeneous A B q) :
    regrade d (regrade e f) = regrade (e.trans d) f := by
  cases e
  cases d
  simp only [actualRegrade_self31]

theorem actualRegrade_eq_iff31 {q r : ℤ} (e : q=r) (f g : Homogeneous A B q) :
    regrade e f = regrade e g ↔ f = g := by
  cases e
  simp only [actualRegrade_self31]

theorem actualRegrade_add31 {q r : ℤ} (e : q=r) (f g : Homogeneous A B q) :
    regrade e (f+g) = regrade e f + regrade e g := by
  cases e
  simp only [actualRegrade_self31]

theorem actualRegrade_smul31 {q r : ℤ} (e : q=r) (a : S) (f : Homogeneous A B q) :
    regrade e (a • f) = a • regrade e f := by
  cases e
  simp only [actualRegrade_self31]

theorem actualRegrade_delta31 {q r : ℤ} (e : q=r) (f : Homogeneous A B q) :
    delta r (regrade e f) = regrade (congrArg (fun n : ℤ => n+1) e) (delta q f) := by
  cases e
  simp only [actualRegrade_self31]

theorem actualRegrade_comp_outer31 {p q r : ℤ} (e : q=r)
    (g : Homogeneous B C q) (f : Homogeneous A B p) :
    compose (regrade e g) f = regrade (congrArg (fun n : ℤ => p+n) e) (compose g f) := by
  cases e
  simp only [actualRegrade_self31]

theorem actualRegrade_comp_inner31 {p q r : ℤ} (e : p=r)
    (g : Homogeneous B C q) (f : Homogeneous A B p) :
    compose g (regrade e f) = regrade (congrArg (fun n : ℤ => n+q) e) (compose g f) := by
  cases e
  simp only [actualRegrade_self31]

#print axioms actualRegrade_self31
#print axioms actualRegrade_trans31
#print axioms actualRegrade_eq_iff31
#print axioms actualRegrade_delta31
#print axioms actualRegrade_comp_outer31
#print axioms actualRegrade_comp_inner31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
