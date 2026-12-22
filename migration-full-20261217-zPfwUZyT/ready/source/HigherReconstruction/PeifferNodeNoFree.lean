import HigherReconstruction.PeifferNodeIdeal
import HigherReconstruction.PeifferNodeOperators

/-! # No free summand of M: every linear functional vanishes along the axis -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S]

namespace Reflection
variable (r : Reflection k S)

variable [NeZero (2:k)]

def extend (f : r.anti →ₗ[r.base] r.base) : Module.End r.base S :=
  (Algebra.linearMap r.base S).comp
    (f.comp ((LinearMap.snd r.base r.base r.anti).comp r.split.symm.toLinearMap))

theorem extend_apply (f : r.anti →ₗ[r.base] r.base) (x : r.anti) :
    r.extend f x.val = (f x).val := by
  have h : r.split.symm x.val = (0,x) := by
    apply r.split.injective
    rw [r.split.apply_symm_apply,r.split_apply]
    exact (zero_add x.val).symm
  change (f (r.split.symm x.val).2).val = _
  rw [h]

variable {r} (P : r.Axes)
include P

theorem on_axis (f : r.anti →ₗ[r.base] r.base) (x : r.anti) : r.eval (f x).val = 0 := by
  obtain ⟨t,ht⟩ := anti_scalar P (r.extend f)
  rw [←r.extend_apply,ht _ (r.skew x),map_mul,r.restrict_anti,zero_mul]

theorem no_free : IsEmpty (FiniteQuotient.Corner r.base r.anti) := by
  refine ⟨fun c => ?_⟩
  have h := on_axis P c.p (c.j 1)
  rw [c.split] at h
  exact one_ne_zero ((map_one r.eval).symm.trans h)

omit [NeZero (2:k)] in
theorem nonzero : Nontrivial r.anti := by
  refine ⟨r.A,0,fun h => ?_⟩
  have g := congrArg Subtype.val h
  change r.a = 0 at g
  have e : (1:S) = 0 := P.inj (by change r.a*1 = r.a*0;rw [g,zero_mul,zero_mul])
  exact one_ne_zero ((map_one r.eval).symm.trans ((congrArg r.eval e).trans (map_zero r.eval)))

#print axioms no_free
#print axioms nonzero
end Reflection
end HigherReconstruction.ResidueDual.Node
