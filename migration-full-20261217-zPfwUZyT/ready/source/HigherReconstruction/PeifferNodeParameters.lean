import HigherReconstruction.PeifferDepthRetract
import HigherReconstruction.PeifferNodeRegular

/-! # A common length-three sequence on S over R
Depth.Weak lists the innermost element last. Thus [s,v,u] represents
the usual order u=a², v=b², s. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
universe u
variable {S : Type u} [CommRing S]

theorem part_single (a y : S) : y ∈ Depth.part [a] S ↔ a ∣ y := by
  rw [Depth.cons]
  constructor
  · rintro ⟨x,hx,t,rfl⟩
    rw [Depth.nil] at hx
    exact ⟨t,by rw [hx,zero_add,smul_eq_mul]⟩
  · rintro ⟨t,rfl⟩
    exact ⟨0,(Depth.nil _).mpr rfl,t,zero_add _⟩

theorem part_pair (a b y : S) :
    y ∈ Depth.part [b,a] S ↔ ∃ u v, y = a*u+b*v := by
  rw [Depth.cons]
  constructor
  · rintro ⟨x,hx,t,rfl⟩
    obtain ⟨u,rfl⟩ := (part_single _ _).mp hx
    exact ⟨u,t,rfl⟩
  · rintro ⟨u,v,rfl⟩
    exact ⟨_,(part_single _ _).mpr ⟨u,rfl⟩,v,rfl⟩

theorem weak_three {a b s : S} (p : RegularPair a b) (h : AbovePair a b s) :
    Depth.Weak S [s,b,a] := by
  refine ⟨⟨⟨trivial,?_⟩,?_⟩,?_⟩
  · intro y hy
    rw [Depth.nil] at hy ⊢
    exact p.cancel (hy.trans (mul_zero a).symm)
  · intro y hy
    exact (part_single _ _).mpr (p.reduce y ((part_single _ _).mp hy))
  · intro y hy
    obtain ⟨u,v,e⟩ := (part_pair _ _ _).mp hy
    exact (part_pair _ _ _).mpr (h u v y e.symm)

namespace Reflection
variable {k : Type u} [Field k] [Algebra k S] (r : Reflection k S)

def squareA : r.base := ⟨r.a^2,by
  change r.σ (r.a^2) = _
  rw [map_pow,r.neg_a,neg_sq]⟩
def squareB : r.base := ⟨r.b^2,by
  change r.σ (r.b^2) = _
  rw [map_pow,r.neg_b,neg_sq]⟩

variable {r} (P : r.Axes) (stable : r.σ r.axisVar = r.axisVar)
def parameters : List r.base := [⟨r.axisVar,stable⟩,r.squareB,r.squareA]

variable [NeZero (2:k)] (inj : Function.Injective (r.b*·))

include P inj in
theorem weak_source : Depth.Weak S (parameters stable) := by
  apply Depth.weak_map (R:=S)
  exact weak_three (squaredRegular P) (axisAbove P inj)

theorem parameters_closed [IsLocalRing r.base] :
    ∀ t ∈ parameters stable, t ∈ maximalIdeal r.base := by
  intro t ht
  have e : r.originMap t.val = 0 := by
    simp only [parameters,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl
    · exact r.origin_axisVar
    · change r.originMap (r.b^2) = _
      rw [map_pow,r.origin_b,zero_pow (by decide : 2 ≠ 0)]
    · change r.originMap (r.a^2) = _
      rw [map_pow,r.origin_a,zero_pow (by decide : 2 ≠ 0)]
  intro u
  exact ((u.map (algebraMap r.base S)).map r.originMap).ne_zero e

#print axioms weak_source
#print axioms parameters_closed
end Reflection
end HigherReconstruction.ResidueDual.Node
