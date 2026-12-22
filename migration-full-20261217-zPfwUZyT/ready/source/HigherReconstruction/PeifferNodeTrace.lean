import HigherReconstruction.PeifferTranspose
import HigherReconstruction.PeifferNodeAuslander

/-! # The invariant trace is a perfect pairing, not just generically
Given an R-valued functional, the skew-coordinate formula yields
x·y + z·σ(y). Invariance forces z = σ(x) by uniqueness. This proves
reflexivity directly and specifies the transpose, without a finiteness
or regular-local-duality theorem. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Reflection
open Module MulOpposite
universe u
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] (r : Reflection k S)

def tr : S →ₗ[r.base] r.base where
  toFun x := ⟨x+r.σ x,by change r.σ (x+r.σ x) = _;rw [map_add,r.involutive x,add_comm]⟩
  map_add' x y := Subtype.ext (by
    change x+y+r.σ (x+y) = x+r.σ x+(y+r.σ y)
    rw [map_add,add_add_add_comm])
  map_smul' a x := Subtype.ext (by
    change a.val*x+r.σ (a.val*x) = a.val*(x+r.σ x)
    rw [map_mul,r.fixed,mul_add])

def traceForm : S →ₗ[r.base] Dual r.base S where
  toFun x := r.tr.comp (LinearMap.mul r.base S x)
  map_add' x y := LinearMap.ext fun z => by
    change r.tr ((x+y)*z) = r.tr (x*z) + r.tr (y*z)
    rw [add_mul,map_add]
  map_smul' a x := LinearMap.ext fun z => by
    change r.tr ((a • x)*z) = a • r.tr (x*z)
    rw [smul_mul_assoc,map_smul]

theorem trace_value (x y : S) :
    (r.traceForm x y).val = x*y+r.σ x*r.σ y := by
  change x*y+r.σ (x*y)=_
  rw [map_mul]

theorem trace_symmetric (x y : S) : r.traceForm x y = r.traceForm y x :=
  congrArg r.tr (mul_comm x y)

variable {r} [NeZero (2:k)] (P : r.Axes)
include P

theorem trace_injective : Function.Injective r.traceForm := by
  intro x y h
  apply (skew_unique P x (r.σ x) y (r.σ y) ?_).1
  intro c
  rw [←r.trace_value,←r.trace_value,h]

theorem trace_surjective : Function.Surjective r.traceForm := by
  intro f
  let F := (Algebra.linearMap r.base S).comp f
  obtain ⟨x,y,g⟩ := skew_exists P F
  have h (c : S) : x*c+y*r.σ c = r.σ y*c + r.σ x*r.σ c := by
    have e := r.fixed (f c)
    change r.σ (F c) = F c at e
    rw [g,map_add,map_mul,map_mul,r.involutive c,add_comm] at e
    exact e.symm
  have t := (skew_unique P x y (r.σ y) (r.σ x) h).2
  refine ⟨x,LinearMap.ext fun c => Subtype.ext ?_⟩
  change (r.traceForm x c).val = F c
  rw [r.trace_value,g,t]

def traceEquiv : S ≃ₗ[r.base] Dual r.base S :=
  LinearEquiv.ofBijective r.traceForm ⟨trace_injective P,trace_surjective P⟩

theorem source_reflexive : IsReflexive r.base S :=
  FiniteQuotient.DualEnd.by_pairing (traceEquiv P) r.trace_symmetric

theorem generator_reflexive : IsReflexive r.base r.V := by
  letI := source_reflexive P
  exact IsReflexive.of_split r.split.toLinearMap r.split.symm.toLinearMap
    (LinearMap.ext r.split.symm_apply_apply)

theorem odd_reflexive : IsReflexive r.base r.anti := by
  letI := generator_reflexive P
  exact IsReflexive.of_split (LinearMap.inr r.base r.base r.anti)
    (LinearMap.snd r.base r.base r.anti) rfl

def endOpp : r.Eᵐᵒᵖ ≃ₐ[r.base] End r.base (Dual r.base r.V) := by
  letI := generator_reflexive P
  exact FiniteQuotient.DualEnd.opposite r.base r.V

theorem endOpp_apply (a : r.E) (f : Dual r.base r.V) (x : r.V) :
    endOpp P (MulOpposite.op a) f x = f (a x) := rfl

#print axioms traceEquiv
#print axioms generator_reflexive
#print axioms odd_reflexive
#print axioms endOpp
end HigherReconstruction.ResidueDual.Node.Reflection
