import HigherReconstruction.PeifferNodeIdeal

/-! # First-order coefficients in the transverse directions
The ambiguity of writing an odd element as a·u+b·v is killed by
restriction to the axis. The same two-generator syzygy will be used
to classify all balanced boundary cycles.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S]

namespace Reflection
variable (r : Reflection k S)

variable [NeZero (2:k)]

theorem decomp (x : S) : ∃ c u v : r.base, x = c.val + (r.a*u.val + r.b*v.val) := by
  obtain ⟨c,v,e⟩ := r.generators (r.minus x)
  refine ⟨r.plus x,c,v,?_⟩
  have h := congrArg Subtype.val e
  change c.val*r.a + v.val*r.b = (r.minus x).val at h
  rw [mul_comm r.a,mul_comm r.b,h]
  exact (r.decompose x).symm

theorem separate (c x : S) (hc : r.σ c = c) (hx : r.σ x = -x)
    (h : c+x=0) : c=0 ∧ x=0 := by
  have e := congrArg r.σ h
  rw [map_add,hc,hx,map_zero] at e
  have g : c=0 := by
    apply cancel_two k
    calc
      _ = c+x+(c+-x) := by abel
      _ = 0 := by rw [h,e,add_zero]
  exact ⟨g,by simpa only [g,zero_add] using h⟩

variable {r} (P : r.Axes)
include P

omit [NeZero (2:k)] in
theorem syzygy {x y : S} (h : r.a*x+r.b*y=0) :
    ∃ t : S, x=r.b*t ∧ y=-(r.a*t) := by
  have e : r.a*x=r.b*(-y) := by rw [mul_neg];exact eq_neg_of_add_eq_zero_left h
  obtain ⟨t,ht⟩ := P.regular _ _ e
  rw [ht, mul_left_comm] at e
  exact ⟨t,P.inj e,by rw [←ht,neg_neg]⟩

theorem mixed (x y : r.base) (h : r.a*x.val + r.b*y.val = 0) :
    r.eval x.val=0 ∧ r.eval y.val=0 := by
  obtain ⟨t,hx,hy⟩ := syzygy P h
  rw [hx,hy,map_mul,map_neg,map_mul,show r.eval r.b=0 from r.restrict_anti r.B,
    show r.eval r.a=0 from r.restrict_anti r.A,
    zero_mul,neg_zero]
  exact ⟨rfl,rfl⟩

theorem independent (c u v d s t : r.base)
    (h : c.val + (r.a*u.val+r.b*v.val) = d.val+(r.a*s.val+r.b*t.val)) :
    r.eval u.val = r.eval s.val ∧ r.eval v.val = r.eval t.val := by
  have f : (c-d : r.base).val + (r.a*(u-s : r.base).val+r.b*(v-t : r.base).val) = 0 := by
    change c.val-d.val + (r.a*(u.val-s.val)+r.b*(v.val-t.val))=0
    rw [mul_sub,mul_sub]
    calc
      _ = c.val+(r.a*u.val+r.b*v.val)-(d.val+(r.a*s.val+r.b*t.val)) := by abel
      _ = 0 := sub_eq_zero.mpr h
  have e := (r.separate _ _ (r.fixed _) (by rw [map_add,map_mul,map_mul,r.neg_a,r.neg_b,
    r.fixed,r.fixed,neg_mul,neg_mul,neg_add]) f).2
  obtain ⟨p,q⟩ := mixed P _ _ e
  exact ⟨sub_eq_zero.mp ((map_sub r.eval u.val s.val).symm.trans p),
    sub_eq_zero.mp ((map_sub r.eval v.val t.val).symm.trans q)⟩

omit P in
def derivative (r : Reflection k S) (x : S) : O k × O k :=
  let d := (r.decomp x).choose_spec
  (r.eval d.choose.val,r.eval d.choose_spec.choose.val)

theorem derivative_of {x : S} (c u v : r.base)
    (h : x = c.val+(r.a*u.val+r.b*v.val)) :
    r.derivative x = (r.eval u.val,r.eval v.val) := by
  have g := (r.decomp x).choose_spec.choose_spec.choose_spec
  obtain ⟨i,j⟩ := independent P _ _ _ c u v (g.symm.trans h)
  exact Prod.ext i j

#print axioms syzygy
#print axioms derivative_of
end Reflection
end HigherReconstruction.ResidueDual.Node
