import HigherReconstruction.D5GeoSupport

/-!
# Prime-chain lower bounds from two regular elements

An elementary argument with multiplicative sets, before any
Noetherian or regular local ring theorem is invoked.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

open GenericDoubleRoot
variable {K : Type*} [Field K] [CharZero K] {L : Type*} [Field L]

namespace Height
variable {U : Type*} [CommRing U]

def NZ (I : Ideal U) (s : U) : Prop := ∀ q : U, s*q ∈ I → q ∈ I

def addOne (I : Ideal U) (s : U) : Ideal U := I ⊔ Ideal.span {s}

theorem add_one_mem (I : Ideal U) (s q : U) :
    q ∈ addOne I s ↔ ∃ r, q - s*r ∈ I := by
  unfold addOne
  constructor
  · intro h
    obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp h
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hb
    exact ⟨r,by rw [← e,add_sub_cancel_right]; exact ha⟩
  · rintro ⟨r,h⟩
    exact Submodule.mem_sup.mpr ⟨_,h,_,Ideal.mem_span_singleton.mpr ⟨r,rfl⟩,sub_add_cancel _ _⟩

theorem interchange {I : Ideal U} {s f : U} (hs : NZ I s)
    (hf : NZ (addOne I s) f) : NZ (addOne I f) s := by
  intro q hq
  obtain ⟨r,hr⟩ := (add_one_mem _ _ _).mp hq
  have hr' : f*r ∈ addOne I s := by
    rw [add_one_mem]
    exact ⟨q,by simpa only [neg_sub] using I.neg_mem hr⟩
  obtain ⟨v,hv⟩ := (add_one_mem _ _ _).mp (hf _ hr')
  rw [add_one_mem]
  refine ⟨v,hs _ ?_⟩
  rw [show s * (q - f*v) = (s*q-f*r) + f*(r-s*v) by ring]
  exact I.add_mem hr (I.mul_mem_left _ hv)

theorem NZ.prime {I : Ideal U} (hp : I.IsPrime) {s : U} (hs : s ∉ I) : NZ I s :=
  fun _ h => (hp.mem_or_mem h).resolve_left hs

theorem NZ.pow {I : Ideal U} {s : U} (h : NZ I s) (n : ℕ) : NZ I (s^n) := by
  intro q e
  induction n with
  | zero => simpa only [pow_zero,one_mul] using e
  | succ n ih =>
    rw [pow_succ',mul_assoc] at e
    exact ih (h _ e)

def avoid (p : Ideal U) (hp : p.IsPrime) (s : U) : Submonoid U where
  carrier := {v | ∃ (n : ℕ) (a : U), a ∉ p ∧ v = s^n * a}
  one_mem' := ⟨0,1,hp.one_notMem,by rw [pow_zero,one_mul]⟩
  mul_mem' := by
    rintro _ _ ⟨n,a,ha,rfl⟩ ⟨m,b,hb,rfl⟩
    exact ⟨n+m,a*b,hp.mul_notMem ha hb,by rw [pow_add];ring⟩

theorem below {p I : Ideal U} (hp : p.IsPrime) (h : I ≤ p) {s : U}
    (hs : s ∈ p) (r : NZ I s) : ∃ q : Ideal U, q.IsPrime ∧ I ≤ q ∧ q < p := by
  have hd : Disjoint (I : Set U) (avoid p hp s) := by
    apply Set.disjoint_left.mpr
    rintro _ hq ⟨n,a,ha,rfl⟩
    exact ha (h (r.pow n a hq))
  obtain ⟨q,hq,hI,hq'⟩ := I.exists_le_prime_disjoint _ hd
  refine ⟨q,hq,hI,lt_of_le_not_ge ?_ ?_⟩
  · intro a ha
    by_contra hn
    exact Set.disjoint_left.mp hq' ha ⟨0,a,hn,by rw [pow_zero,one_mul]⟩
  · intro hle
    exact Set.disjoint_left.mp hq' (hle hs) ⟨1,1,hp.one_notMem,by rw [pow_one,mul_one]⟩

def One (I p : Ideal U) : Prop := ∃ q : Ideal U, q.IsPrime ∧ I ≤ q ∧ q < p

def Two (I p : Ideal U) : Prop :=
  ∃ q : Ideal U, q.IsPrime ∧ q < p ∧ One I q

def Three (I p : Ideal U) : Prop :=
  ∃ q : Ideal U, q.IsPrime ∧ q < p ∧ Two I q

theorem two_of_regular {p I : Ideal U} (hp : p.IsPrime) (h : I ≤ p) {s v : U}
    (hs : s ∈ p) (hv : v ∈ p) (rs : NZ I s) (rv : NZ (addOne I s) v) :
    Two I p := by
  have h₁ : addOne I s ≤ p := sup_le h (by rwa [Ideal.span_singleton_le_iff_mem])
  obtain ⟨q,hq,hq₁,hq₂⟩ := below hp h₁ hv rv
  have hs' : s ∈ q := by
    have hl := (show Ideal.span {s} ≤ addOne I s from le_sup_right).trans hq₁
    rwa [Ideal.span_singleton_le_iff_mem] at hl
  exact ⟨q,hq,hq₂,below hq (le_sup_left.trans hq₁) hs' rs⟩

end Height

end HigherReconstruction.D5Contact.Formal.Geometry
