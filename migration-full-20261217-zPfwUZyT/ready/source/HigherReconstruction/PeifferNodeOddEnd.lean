import HigherReconstruction.PeifferNodeReflexive

/-! # Every endomorphism of the odd module is multiplication by a unique invariant
The same regular-pair argument used in the skew chart identifies the endomorphism
*algebra*, not merely the generic rank of the module. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Reflection
universe u
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] (r : Reflection k S)
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 920000

variable [NeZero (2:k)]
def oddExtend (f : Module.End r.base r.anti) : Module.End r.base S :=
  r.anti.subtype.comp
    (f.comp ((LinearMap.snd r.base r.base r.anti).comp r.split.symm.toLinearMap))

theorem oddExtend_apply (f : Module.End r.base r.anti) (x : r.anti) :
    r.oddExtend f x.val = (f x).val := by
  have h : r.split.symm x.val = (0,x) := by
    apply r.split.injective
    rw [r.split.apply_symm_apply,r.split_apply]
    exact (zero_add x.val).symm
  change (f (r.split.symm x.val).2).val = _
  rw [h]

variable {r} (P : r.Axes)
include P

theorem oddEnd_surj :
    Function.Surjective (Algebra.ofId r.base (Module.End r.base r.anti)) := by
  intro f
  obtain ⟨t,h⟩ := anti_scalar P (r.oddExtend f)
  have e (x : r.anti) : (f x).val = x.val * t :=
    (r.oddExtend_apply f x).symm.trans (h _ (r.skew x))
  have ht : r.σ t = t := by
    have z := r.skew (f r.A)
    rw [e,map_mul,r.skew,neg_mul] at z
    exact P.inj (neg_injective z)
  refine ⟨⟨t,ht⟩,LinearMap.ext (fun x => Subtype.ext ?_)⟩
  change t*x.val = (f x).val
  rw [e,mul_comm]

omit [NeZero (2:k)] in
theorem oddEnd_inj :
    Function.Injective (Algebra.ofId r.base (Module.End r.base r.anti)) := by
  intro a b h
  have e := congrArg (fun z : Module.End r.base r.anti => (z r.A).val) h
  change a.val*r.a = b.val*r.a at e
  rw [mul_comm a.val,mul_comm b.val] at e
  exact Subtype.ext (P.inj e)

def oddEnd : r.base ≃ₐ[r.base] Module.End r.base r.anti :=
  AlgEquiv.ofBijective (Algebra.ofId _ _) ⟨oddEnd_inj P,oddEnd_surj P⟩

theorem oddEnd_apply (a : r.base) (x : r.anti) : oddEnd P a x = a • x := rfl

theorem distinct : IsEmpty (r.base ≃ₗ[r.base] r.anti) :=
  ⟨fun e => (no_free P).false ⟨e.symm.toLinearMap,e.toLinearMap,e.symm_apply_apply⟩⟩

#print axioms oddEnd
#print axioms distinct
end HigherReconstruction.ResidueDual.Node.Reflection
