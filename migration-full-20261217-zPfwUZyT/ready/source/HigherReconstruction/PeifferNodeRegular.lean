import HigherReconstruction.PeifferKoszulAxis
import HigherReconstruction.D5GeoRegularPair

/-! # The parameter s stays regular modulo (a²,b²)
Raising the two transverse generators is essential: a,b do not belong
to the invariant ring R. The power cancellation lemmas are those also
used in §8, specialized here to the formal node. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open D5Contact.Formal.Geometry
universe u
variable {S : Type u} [CommRing S]

def AbovePair (a b s : S) : Prop :=
  ∀ u v x, a*u+b*v=s*x → ∃ c d, x=a*c+b*d

namespace AbovePair
variable {a b s : S}

theorem swap (h : AbovePair a b s) : AbovePair b a s := by
  intro u v x e
  obtain ⟨c,d,t⟩ := h v u x ((add_comm _ _).trans e)
  exact ⟨d,c,t.trans (add_comm _ _)⟩

theorem grow (h : AbovePair a b s) (p : RegularPair a b) :
    AbovePair (a^2) b s := by
  intro u v x e
  rw [pow_two,mul_assoc] at e
  obtain ⟨j,l,hx⟩ := h _ _ _ e
  have factor : a*(s*j-a*u) = b*(v-s*l) := by
    rw [hx,mul_add,mul_left_comm s a,mul_left_comm s b] at e
    rw [mul_sub,mul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [←e,add_comm])
  obtain ⟨t,ht⟩ := p.reduce _ ⟨_,factor.symm⟩
  rw [ht,mul_left_comm b a] at factor
  have g := (sub_eq_iff_eq_add.mp (p.cancel factor)).trans (add_comm _ _)
  obtain ⟨c,d,hj⟩ := h _ _ _ g.symm
  exact ⟨c,a*d+l,by rw [hx,hj,pow_two];ring⟩

theorem opposite (p : RegularPair a b) (inj : Function.Injective (b * ·)) :
    RegularPair b a where
  cancel := inj
  reduce x h := by
    obtain ⟨v,hv⟩ := h
    obtain ⟨t,ht⟩ := p.reduce _ ⟨x,hv.symm⟩
    rw [ht,mul_left_comm b a] at hv
    exact ⟨t,p.cancel hv⟩

theorem squares (h : AbovePair a b s) (p : RegularPair a b)
    (inj : Function.Injective (b * ·)) : AbovePair (a^2) (b^2) s := by
  have q : RegularPair b (a^2) :=
    ⟨inj,fun x hx => by simpa using (opposite p inj).divides 1 2 x (by simpa)⟩
  exact (((h.grow p).swap).grow q).swap
end AbovePair

namespace Reflection
variable {k : Type u} [Field k] [Algebra k S] {r : Reflection k S} (P : r.Axes)
include P

theorem pairRegular : RegularPair r.a r.b :=
  ⟨P.inj,fun x ⟨v,hv⟩ => P.regular v x hv.symm⟩

theorem squaredRegular : RegularPair (r.a^2) (r.b^2) :=
  ⟨(pairRegular P).power_cancel 2,(pairRegular P).divides 2 2⟩

theorem axisAbove [NeZero (2:k)] (inj : Function.Injective (r.b*·)) :
    AbovePair (r.a^2) (r.b^2) r.axisVar :=
  AbovePair.squares (fun x y c e => (ops P).last x y c e) (pairRegular P) inj

#print axioms squaredRegular
#print axioms axisAbove
end Reflection
end HigherReconstruction.ResidueDual.Node
