import HigherReconstruction.HHPeriodVerdier

/-!
# §4.1: lifting one power and refining every roof out of Q

The element chosen by the comparison on the free object is fixed once
and for all. Its successive shifted powers factor through the denominator
of an arbitrary roof, arbitrarily far to the left.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
variable {O : Type v} {U : Type w} {C V : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  {X Y Z T Q : O} {q : Functor C V id} {F : Functor C D f} {G : Functor V D f}

structure Lift (q : Functor C V id) (F : Functor C D f) (Q : O) where
  s : ℤ
  neg : s < 0
  a : C.Hom Q Q
  grade : a ∈ C.W Q Q s
  image : D.Iso (f Q) (f Q) s
  image_eq : image.hom = F.map a
  quot : V.Iso Q Q s
  quot_eq : quot.hom = q.map a

theorem Functor.Tail.lift_of (h : F.Tail Q) (v : RoofCalculus q (C.Bounded Q))
    (cones : C.Cones) (sh : C.Shifts) {s : ℤ} (hs : s < 0) (u : D.Iso (f Q) (f Q) s) :
    ∃ m : ℕ, 0 < m ∧ ∃ η : Lift q F Q, η.s = (m:ℤ)*s ∧ F.map η.a = (u.pow m).hom := by
  obtain ⟨N,p⟩ := h.negative
  obtain ⟨m,hm,hN⟩ := arbitrarily_negative hs (min N (-1))
  obtain ⟨a,ha,e⟩ := F.full_at (p _ (le_trans hN (min_le_left _ _))).surjective (u.pow m).grade
  obtain ⟨z,hz⟩ := h.invert_homogeneous v cones sh ha (u.pow m) e.symm
  exact ⟨m,hm,⟨(m:ℤ)*s,by omega,a,ha,u.pow m,e.symm,z,hz⟩,rfl,e⟩

theorem Functor.Tail.lift (h : F.Tail Q) (v : RoofCalculus q (C.Bounded Q))
    (cones : C.Cones) (sh : C.Shifts) : Nonempty (Lift q F Q) := by
  obtain ⟨s,hs,⟨u⟩⟩ := h.period
  obtain ⟨_,_,η,_,_⟩ := h.lift_of v cones sh hs u
  exact ⟨η⟩

namespace Lift
variable (η : Lift q F Q)

theorem qpow (n : ℕ) : (η.quot.pow n).hom = q.map (C.pow η.a n) :=
  q.pow_iso η.quot η.quot_eq n

theorem fpow (n : ℕ) : (η.image.pow n).hom = F.map (C.pow η.a n) :=
  F.pow_iso η.image η.image_eq n

theorem through {s : C.Hom Z Q} (d : C.Den (C.Bounded Q) s) :
    ∃ N : ℤ, ∀ n : ℕ, (n:ℤ)*η.s ≤ N →
      ∃ e ∈ C.W Q Z ((n:ℤ)*η.s), C.mul e s = C.pow η.a n := by
  obtain ⟨T,t,c,tri,N,h⟩ := d
  refine ⟨N,fun n hn => ?_⟩
  have z := h _ hn _ (C.mul_mem' (C.pow_mem η.grade n) tri.gb (by omega))
  exact tri.factor (C.pow_mem η.grade n) z

/-- Given a desired bound M on the new right arrow, obtain the actual
power, a map through the old roof, and the refined right arrow. -/
theorem refine_roof {s : C.Hom Z Q} {i : ℤ} {b : C.Hom Z Y} {a : V.Hom Q Y}
    (d : C.Den (C.Bounded Q) s) (hb : b ∈ C.W Z Y i)
    (r : V.mul (q.map s) a = q.map b) (M : ℤ) :
    ∃ n : ℕ, 0 < n ∧ (n:ℤ)*η.s+i ≤ M ∧
      ∃ e ∈ C.W Q Z ((n:ℤ)*η.s), C.mul e s = C.pow η.a n ∧
        C.mul e b ∈ C.W Q Y ((n:ℤ)*η.s+i) ∧
        V.mul (η.quot.pow n).hom a = q.map (C.mul e b) := by
  obtain ⟨N,t⟩ := η.through d
  obtain ⟨n,hn,nd⟩ := arbitrarily_negative η.neg (min N (M-i))
  obtain ⟨e,he,fact⟩ := t n (by omega)
  refine ⟨n,hn,by omega,e,he,fact,C.mul_mem he hb,?_⟩
  rw [η.qpow,← fact,q.mul,V.assoc,r,q.mul]

theorem refine_any (v : RoofCalculus q (C.Bounded Q)) {a : V.Hom Q Y} {i : ℤ}
    (ha : a ∈ V.W Q Y i) (M : ℤ) :
    ∃ n : ℕ, 0 < n ∧ (n:ℤ)*η.s+i ≤ M ∧
      ∃ b ∈ C.W Q Y ((n:ℤ)*η.s+i), V.mul (η.quot.pow n).hom a = q.map b := by
  obtain ⟨Z,s,b,d,hb,e⟩ := v.represent ha
  obtain ⟨n,hn,hN,t,_,_,hg,refined⟩ := η.refine_roof d hb e M
  exact ⟨n,hn,hN,C.mul t b,hg,refined⟩

end Lift
end Cat

end HigherReconstruction.Periodic
