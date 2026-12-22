import HigherReconstruction.KDCorner
import HigherReconstruction.PeifferStable

/-! The degree-zero image descends through exactly Standard.actual, with no choice of H⁰ marking. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.ExactImage
open Periodic Periodic.Cat Periodic.Cat.DG Standard HHPrimitive.COS
attribute [local instance] Cat.finite_prod
universe u v
set_option maxHeartbeats 1250000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 120000
variable {k T M : Type u} [Field k] [CommRing T]
  [AddCommGroup M] [Module T M] [Module.Finite T M]
  {O : Type v} {D : Cat.{u} O}
  {Γ : ∀ (U : Type u) [AddCommGroup U] [Module T U] [Module.Finite T U], O}
  (F : ExactImage T D Γ) (free : D.IsZero (Γ T))

include F free in
theorem kills_through {a : Module.End T M} (h : Through a) : F.map a = 0 := by
  obtain ⟨ι,hι,f,v,eq⟩ := h
  have rep : a = ∑ i, ((LinearMap.id : T →ₗ[T] T).smulRight (v i)).comp (f i) := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    exact (eq x).symm
  rw [rep,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [← F.comp,D.to_zero free (F.map (f i)),D.zero_mul]

include F free in
theorem same_class {a b : Module.End T M}
    (h : Ideal.Quotient.mk (freeIdeal T M) a = Ideal.Quotient.mk _ b) :
    F.map a = F.map b := by
  rw [←sub_eq_zero,←map_sub] at h
  rw [←sub_eq_zero,←map_sub]
  exact F.kills_through free (a:=a-b) (Ideal.Quotient.eq_zero_iff_mem.mp h)

def stableClass (x : Stable T M) : D.W (Γ M) (Γ M) 0 :=
  ⟨F.map (Classical.choose (Ideal.Quotient.mk_surjective x)),F.grade _⟩

include free in
theorem stable_mk (a : Module.End T M) :
    (F.stableClass (Ideal.Quotient.mk (freeIdeal T M) a)).val = F.map a :=
  F.same_class free (Classical.choose_spec (Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk (freeIdeal T M) a)))

include free in
theorem stable_one :
    (F.stableClass (1 : Stable T M)).val = D.one (Γ M) :=
  (F.stable_mk free 1).trans (F.identity M)

include free in
theorem stable_mul (x y : Stable T M) :
    (F.stableClass (x*y)).val = D.mul (F.stableClass y).val (F.stableClass x).val := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [←map_mul,F.stable_mk free,F.stable_mk free,F.stable_mk free,F.comp]
  rfl

include free in
theorem stable_add (x y : Stable T M) :
    (F.stableClass (x+y)).val = (F.stableClass x).val + (F.stableClass y).val := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [←map_add,F.stable_mk free,F.stable_mk free,F.stable_mk free,map_add]

variable (k) [Algebra k T] [Module k M] [IsScalarTower k T M]

include free in
theorem clipped (a : Module.End T (T × M)) :
    (F.stableClass ((actual k).symm ((C T M).read k a))).val = F.map (clip a) := by
  rw [actual_inv,F.stable_mk free]

#print axioms kills_through
#print axioms same_class
#print axioms stable_mul
#print axioms clipped

end HigherReconstruction.FiniteQuotient.ExactImage
