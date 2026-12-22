import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Module.Prod
import HigherReconstruction.GGZariski
import HigherReconstruction.PeifferStableMap
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.Localization.Basic

/-! The free vertex gives the literal column Ae. Its free factor is
eAe = R e. We take M = (1-e)Ae without choosing a splitting or a
lift of sections. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Column
universe u
set_option maxHeartbeats 1000000

variable (R : Type u) {A : Type u} [CommRing R] [Ring A] [Algebra R A] (e : A)

def rest : Submodule R A where
  carrier := {x | x*e=x ∧ e*x=0}
  zero_mem' := ⟨zero_mul _,mul_zero _⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨by rw [add_mul,hx.1,hy.1],by rw [mul_add,hx.2,hy.2,zero_add]⟩
  smul_mem' := by
    intro r x hx
    exact ⟨by rw [smul_mul_assoc,hx.1],by rw [mul_smul_comm,hx.2,smul_zero]⟩

def put : (R × ↥(rest R e)) →ₗ[R] A where
  toFun x := x.1 • e + x.2.val
  map_add' := by
    intro x y
    change (x.1+y.1) • e + (x.2.val+y.2.val) =
      (x.1 • e + x.2.val) + (y.1 • e + y.2.val)
    rw [add_smul,add_add_add_comm]
  map_smul' := by
    intro r x
    change (r*x.1) • e + r • x.2.val = r • (x.1 • e + x.2.val)
    rw [mul_smul,smul_add]

theorem put_first : put R e (1,0) = e := by
  change (1:R) • e + (0:A) = e
  rw [one_smul,add_zero]

structure Scalar : Prop where
  idem : e * e = e
  corner : ∀ x : A, ∃! r : R, e*x*e = r • e

variable {R e}
namespace Scalar
variable (h : Scalar R e)

def coeff : A →ₗ[R] R where
  toFun x := (h.corner x).exists.choose
  map_add' x y := by
    refine (ExistsUnique.unique (h.corner (x+y)) (h.corner (x+y)).exists.choose_spec ?_)
    rw [mul_add,add_mul,add_smul]
    exact congrArg₂ (fun a b : A => a + b)
      (h.corner x).exists.choose_spec (h.corner y).exists.choose_spec
  map_smul' r x := by
    refine (ExistsUnique.unique (h.corner (r • x)) (h.corner (r • x)).exists.choose_spec ?_)
    change e * (r • x) * e = (r * (h.corner x).exists.choose) • e
    rw [mul_smul_comm,smul_mul_assoc,mul_smul]
    exact congrArg (fun a : A => r • a) (h.corner x).exists.choose_spec

theorem coeff_spec (x : A) : e*x*e = h.coeff x • e := (h.corner x).exists.choose_spec

include h in
theorem put_right (v : R × ↥(rest R e)) : put R e v * e = put R e v := by
  change (v.1 • e + v.2.val)*e = v.1 • e + v.2.val
  rw [add_mul,smul_mul_assoc,h.idem,v.2.property.1]

include h in
theorem put_left (v : R × ↥(rest R e)) : e * put R e v = v.1 • e := by
  change e*(v.1 • e + v.2.val) = v.1 • e
  rw [mul_add,mul_smul_comm,h.idem,v.2.property.2,add_zero]

theorem coeff_put (v : R × ↥(rest R e)) : h.coeff (put R e v) = v.1 := by
  refine (h.corner _).unique (h.coeff_spec _) ?_
  rw [h.put_left,smul_mul_assoc,h.idem]

def take : A →ₗ[R] (R × ↥(rest R e)) where
  toFun x := (h.coeff x,⟨x*e - h.coeff x • e,by
    constructor
    · rw [sub_mul,mul_assoc,h.idem,smul_mul_assoc,h.idem]
    · rw [mul_sub,←mul_assoc,h.coeff_spec,mul_smul_comm,h.idem,sub_self]⟩)
  map_add' x y := by
    refine Prod.ext (map_add h.coeff x y) (Subtype.ext ?_)
    change (x+y)*e - h.coeff (x+y) • e =
      (x*e-h.coeff x • e) + (y*e-h.coeff y • e)
    rw [add_mul,map_add,add_smul,add_sub_add_comm]
  map_smul' r x := by
    refine Prod.ext (map_smul h.coeff r x) (Subtype.ext ?_)
    change (r • x)*e - h.coeff (r • x) • e = r • (x*e-h.coeff x • e)
    rw [smul_mul_assoc,map_smul,smul_eq_mul,mul_smul,smul_sub]

theorem put_take (x : A) : put R e (h.take x) = x*e := by
  change h.coeff x • e + (x*e - h.coeff x • e) = _
  rw [add_comm,sub_add_cancel]

theorem take_put (v : R × ↥(rest R e)) : h.take (put R e v) = v := by
  refine Prod.ext (h.coeff_put v) (Subtype.ext ?_)
  change put R e v * e - h.coeff (put R e v) • e = v.2.val
  rw [h.put_right,h.coeff_put]
  exact add_sub_cancel_left _ _

include h in
theorem put_injective : Function.Injective (put R e) :=
  Function.LeftInverse.injective h.take_put

#print axioms coeff
#print axioms take
#print axioms put_take
#print axioms take_put
#print axioms put_injective
end Scalar
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Column
end

/-! The push map is the algebra action on the column at the extending
vertex. On the smooth locus, this column is a generator. Two explicit
denominator tests show why this implies a stalk isomorphism; no
localization of Hom or domain assumptions are required. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Column
open GenericDoubleRoot Singular FiniteQuotient.Standard
universe u
set_option maxHeartbeats 1400000

section
variable (R : Type u) {A : Type u} [CommRing R] [Ring A] [Algebra R A]

def through (e : A) : Submodule R A := Submodule.span R {x | ∃ a b : A, a * e * b = x}

variable {R} {M : Type u} [AddCommGroup M] [Module R M] {e : A}
    (u : A →ₐ[R] Module.End R (R × M)) (j : (R × M) →ₗ[R] A)
    (read : ∀ x, j (u x (1,0)) = x * e)
    (one : ∀ x, u (j x) (1,0) = x)
    (free : u e = (C R M).e)

include read in
theorem annihilate (x : A) (hx : u x = 0) (z : A) (hz : z ∈ through R e) :
    x*z = 0 := by
  refine Submodule.span_induction ?_ (mul_zero x) ?_ ?_ hz
  · rintro _ ⟨a,b,rfl⟩
    rw [←mul_assoc,←mul_assoc,←read,map_mul,hx,zero_mul,LinearMap.zero_apply,map_zero,zero_mul]
  · intro a b _ _ ha hb
    rw [mul_add,ha,hb,zero_add]
  · intro r a _ ha
    rw [mul_smul_comm,ha,smul_zero]

include one free in
theorem lift_piece (f : Module.End R (R × M)) (a b : A) :
    u (j (f (u a (1,0))) * (e * b)) = f * u (a * e * b) := by
  simp only [map_mul,free]
  apply LinearMap.ext
  intro z
  simp only [Module.End.mul_apply]
  have hz : (C R M).e (u b z) = (u b z).1 • ((1:R),(0:M)) := by
    apply Prod.ext
    · change (u b z).1 = (u b z).1 * 1
      rw [mul_one]
    · change (0:M) = (u b z).1 • (0:M)
      rw [smul_zero]
  rw [hz,map_smul,one,map_smul,map_smul]

include one free in
theorem lift (f : Module.End R (R × M)) (z : A) (hz : z ∈ through R e) :
    ∃ x, u x = f * u z := by
  refine Submodule.span_induction ?_ ⟨0,by rw [map_zero,mul_zero]⟩ ?_ ?_ hz
  · rintro _ ⟨a,b,rfl⟩
    exact ⟨_,lift_piece u j one free f a b⟩
  · rintro a b _ _ ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,by rw [map_add,hx,hy,map_add,mul_add]⟩
  · rintro r a _ ⟨x,hx⟩
    exact ⟨r • x,by rw [map_smul,hx,map_smul,mul_smul_comm]⟩

include read one free in
theorem stalk (S : Submonoid R)
    (full : ∃ a : S, (a:R) • (1:A) ∈ through R e) :
    Function.Bijective (Zariski.localized S u.toLinearMap) := by
  obtain ⟨a,h⟩ := full
  constructor
  · apply (Zariski.test_inj _ _).mpr
    intro x hx
    exact ⟨a,by simpa only [mul_smul_comm,mul_one] using annihilate u j read x hx _ h⟩
  · apply (Zariski.test_surj _ _).mpr
    intro f
    obtain ⟨x,hx⟩ := lift u j one free f _ h
    exact ⟨a,x,by simpa only [map_smul,map_one,mul_smul_comm,mul_one] using hx⟩
end

#print axioms annihilate
#print axioms lift_piece
#print axioms lift
#print axioms stalk
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Column
end

/-! Build the algebra map out of the sections of End(T) from the
extending idempotent alone, and prove it is an isomorphism at each
smooth stalk where the extending column generates. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Column
open GenericDoubleRoot Singular FiniteQuotient.Standard
universe u
set_option maxHeartbeats 1400000
namespace Scalar
section
variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A] {e : A} (h : Scalar R e)

def act (a : A) : Module.End R (R × ↥(rest R e)) :=
  h.take.comp ((LinearMap.mulLeft R a).comp (put R e))

theorem put_act (a : A) (x : R × ↥(rest R e)) :
    put R e (h.act a x) = a * put R e x := by
  change put R e (h.take (a * put R e x)) = _
  rw [h.put_take,mul_assoc,h.put_right]

def push : A →ₐ[R] Module.End R (R × ↥(rest R e)) where
  toFun := h.act
  map_one' := by
    apply LinearMap.ext
    intro x
    apply h.put_injective
    change put R e (h.act 1 x) = put R e x
    rw [h.put_act,one_mul]
  map_zero' := by
    apply LinearMap.ext
    intro x
    apply h.put_injective
    change put R e (h.act 0 x) = put R e 0
    rw [h.put_act,zero_mul,map_zero]
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    apply h.put_injective
    change put R e (h.act (a*b) x) = put R e (h.act a (h.act b x))
    rw [h.put_act,h.put_act,h.put_act,mul_assoc]
  map_add' a b := by
    apply LinearMap.ext
    intro x
    apply h.put_injective
    change put R e (h.act (a+b) x) = put R e (h.act a x + h.act b x)
    rw [h.put_act,map_add,h.put_act,h.put_act,add_mul]
  commutes' r := by
    apply LinearMap.ext
    intro x
    apply h.put_injective
    change put R e (h.act (algebraMap R A r) x) = put R e (r • x)
    rw [h.put_act,map_smul,Algebra.smul_def]

theorem push_read (a : A) : put R e (h.push a (1,0)) = a * e := by
  change put R e (h.act a (1,0)) = _
  rw [h.put_act,put_first]

theorem push_one (x : R × ↥(rest R e)) : h.push (put R e x) (1,0) = x := by
  apply h.put_injective
  rw [h.push_read,h.put_right]

theorem push_free : h.push e = (C R ↥(rest R e)).e := by
  apply LinearMap.ext
  intro v
  apply h.put_injective
  change put R e (h.act e v) = put R e (v.1,0)
  rw [h.put_act,h.put_left]
  exact (add_zero _).symm
end

section
variable {K : Type u} [Field K] {c : K} {A : Type u} [Ring A]
    [Algebra (Local.BaseRing c) A] {e : A} (h : Scalar (Local.BaseRing c) e)
local notation "R" => Local.BaseRing c

theorem push_off
    (full : ∀ (p : Ideal R) [p.IsPrime], Zariski.smooth c p →
      ∃ a : p.primeCompl, (a:R) • (1:A) ∈ through R e) :
    Zariski.Off c (X:=A) (Y:=Module.End R (R × ↥(rest R e))) h.push.toLinearMap :=
  fun p _ hp => stalk h.push (put R e) h.push_read h.push_one h.push_free p.primeCompl (full p hp)
end

#print axioms push
#print axioms push_read
#print axioms push_one
#print axioms push_free
#print axioms push_off
end Scalar
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Column
end

/-! Fullness on a smooth stalk follows from the matrix presentation
given by a local trivialization respecting the free line. Denominators
in the two matrix units are independent; they are not assumed to lift
as integral sections. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Column
universe u
set_option maxHeartbeats 1400000
variable {R A B : Type u} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    (S : Submonoid R) (f : A →ₐ[R] B) [IsLocalizedModule S f.toLinearMap]

/-- Membership after clearing one scalar denominator. Closure under
addition uses a common *product* denominator; no cancellation in A. -/
def cleared (e : A) : Submodule R B where
  carrier := {y | ∃ s : S, ∃ x ∈ through R e, f x = (s:R) • y}
  zero_mem' := ⟨1,0,(through R e).zero_mem,by rw [map_zero,smul_zero]⟩
  add_mem' := by
    rintro y z ⟨s,x,hx,ex⟩ ⟨t,w,hw,ew⟩
    refine ⟨s*t,(t:R) • x + (s:R) • w,(through R e).add_mem
      ((through R e).smul_mem _ hx) ((through R e).smul_mem _ hw),?_⟩
    rw [map_add,map_smul,map_smul,ex,ew,Submonoid.coe_mul,smul_add,
      ←mul_smul,←mul_smul,mul_comm (t:R) (s:R)]
  smul_mem' := by
    rintro r y ⟨s,x,hx,ex⟩
    refine ⟨s,r • x,(through R e).smul_mem _ hx,?_⟩
    rw [map_smul,ex,smul_comm r (s:R)]

theorem local_piece (e : A) (x y : B) :
    x * f e * y ∈ cleared S f e := by
  obtain ⟨⟨a,s⟩,hs⟩ := IsLocalizedModule.surj S f.toLinearMap x
  obtain ⟨⟨b,t⟩,ht⟩ := IsLocalizedModule.surj S f.toLinearMap y
  change (s:R) • x = f a at hs
  change (t:R) • y = f b at ht
  refine ⟨s*t,a*e*b,Submodule.subset_span ⟨a,b,rfl⟩,?_⟩
  change f (a*e*b) = ((s*t:S):R) • (x * f e * y)
  rw [map_mul,map_mul,←hs,←ht,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    Submonoid.coe_mul,mul_smul]

theorem clear (e : A) (h : (1:B) ∈ cleared S f e) :
    ∃ a : S, (a:R) • (1:A) ∈ through R e := by
  obtain ⟨s,x,hx,m⟩ := h
  have he : f.toLinearMap x = f.toLinearMap ((s:R) • (1:A)) := by
    change f x = f ((s:R) • (1:A))
    rw [map_smul,map_one,m]
  obtain ⟨t,ht⟩ := (IsLocalizedModule.eq_iff_exists S f.toLinearMap).mp he
  change (t:R) • x = (t:R) • ((s:R) • (1:A)) at ht
  refine ⟨t*s,?_⟩
  rw [Submonoid.coe_mul,mul_smul,←ht]
  exact (through R e).smul_mem _ hx

section
variable {n : ℕ} {T : Type u} [CommRing T] [Algebra R T]
    (z : A →ₐ[R] Matrix (Fin n) (Fin n) T) [IsLocalizedModule S z.toLinearMap]

theorem matrix_full (e : A) (k : Fin n) (h : z e = Matrix.single k k 1) :
    ∃ a : S, (a:R) • (1:A) ∈ through R e := by
  apply clear S z e
  let N := cleared S z e
  rw [Matrix.matrix_eq_sum_single (1:Matrix (Fin n) (Fin n) T)]
  refine N.sum_mem (fun i _ => N.sum_mem (fun j _ => ?_))
  have h' := local_piece S z e
    (Matrix.single i k ((1:Matrix (Fin n) (Fin n) T) i j)) (Matrix.single k j 1)
  rw [h,Matrix.single_mul_single_same,Matrix.single_mul_single_same,mul_one,mul_one] at h'
  exact h'
end

#print axioms local_piece
#print axioms clear
#print axioms matrix_full
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Column
end

/-! Geometric input to push: on each smooth stalk the bundle has a
local frame with the extending line as a basis vector. No rank or
inverse to the push map is given, even at a smooth point. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Column
open GenericDoubleRoot Singular
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000

variable {K : Type u} [Field K] (c : K) {A : Type u} [Ring A]
    [Algebra (Local.BaseRing c) A] (e : A)
local notation "R" => Local.BaseRing c

def SmoothChart : Prop :=
  ∀ (p : Ideal R) [p.IsPrime], Zariski.smooth c p →
    ∃ (n : ℕ) (k : Fin n)
      (z : A →ₐ[R] Matrix (Fin n) (Fin n) (Localization p.primeCompl)),
      IsLocalizedModule p.primeCompl z.toLinearMap ∧ z e = Matrix.single k k 1

variable {c e}
theorem Scalar.off_smooth (h : Scalar (Local.BaseRing c) e) (chart : SmoothChart c e) :
    Zariski.Off c (X:=A) (Y:=Module.End R (R × ↥(rest R e))) h.push.toLinearMap := by
  apply h.push_off
  intro p hp hs
  obtain ⟨n,k,z,hz,he⟩ := chart p hs
  letI := hz
  exact matrix_full p.primeCompl z e k he

#print axioms SmoothChart
#print axioms Scalar.off_smooth
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Column
end
