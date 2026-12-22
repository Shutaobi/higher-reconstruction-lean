import HigherReconstruction.PeifferNodeBracket
import HigherReconstruction.PeifferNodeLinear

/-! # Computing ker ∂ in the skew presentation, I: all cycles
Each balanced class can be written p⊗1+1⊗q+a⊗y+b⊗t with q,y,t odd.
Vanishing of both skew coordinates forces p=q=0 and ay+bt=0.
Regularity then leaves only the alternating generator.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u
variable {k S Λ : Type u} [Field k] [CommRing S] [Algebra k S] [Ring Λ] [Algebra k Λ]
open scoped TensorProduct

namespace Auslander
variable {r : Reflection k S} {W : IdempotentWords k Λ} (Y : Auslander W r)
variable [NeZero (2:k)]

omit [NeZero (2:k)] in
theorem zero_pair {x y : S} (h : Y.pair (x,y)=0) : x=0 ∧ y=0 := by
  have e := Y.pair.injective (h.trans (show Y.pair (0,0)=0 by rw [Y.of_j,map_zero]).symm)
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

omit [NeZero (2:k)] in
theorem plus_pair (p : S) (q y t : r.anti) :
    let z := Y.br p 1 + Y.br 1 q.val + Y.br r.a y.val + Y.br r.b t.val
    let n := q.val+(r.a*y.val+r.b*t.val)
    W.bd z+W.bd z = Y.pair (p+n,p-n) := by
  dsimp only
  simp only [map_add]
  have h (A B C D : Λ) : (A+B+C+D)+(A+B+C+D) = (A+A)+(B+B)+(C+C)+(D+D) := by abel
  rw [h,Y.boundary_pair,Y.boundary_pair,Y.boundary_pair,Y.boundary_pair,
    Y.pair_add,Y.pair_add,Y.pair_add,map_one,mul_one,one_mul,r.skew,r.skew,r.skew,
    one_mul,mul_neg,mul_neg]
  congr 2 <;> abel

theorem kernel_form (z : W.D) (hz : W.bd z=0) :
    ∃ y t : r.anti, z=Y.br r.a y.val+Y.br r.b t.val ∧ r.a*y.val+r.b*t.val=0 := by
  obtain ⟨p,q,y,t,rfl⟩ := Y.simple z
  have h := (Y.plus_pair p q y t).symm
  rw [hz,add_zero] at h
  obtain ⟨e,g⟩ := Y.zero_pair h
  have p0 : p=0 := by
    rw [←sub_eq_zero.mp g] at e
    exact cancel_two k _ e
  rw [p0,zero_add] at e
  have f := (r.separate _ _
    (show r.σ (r.a*y.val+r.b*t.val)=r.a*y.val+r.b*t.val by
      rw [map_add,r.even_product r.neg_a (r.skew y),r.even_product r.neg_b (r.skew t)])
    (r.skew q) ((add_comm _ _).trans e))
  refine ⟨y,t,?_,f.1⟩
  rw [p0,Y.br0,f.2,Y.brz,add_zero,zero_add]

def delta (c : S) : W.D := Y.br r.a (r.b*c)-Y.br r.b (r.a*c)

theorem cycle (c : S) : W.bd (Y.delta c) = 0 := by
  rw [delta,map_sub]
  apply sub_eq_zero.mpr
  apply double_cancel (k:=k)
  rw [Y.boundary_pair,Y.boundary_pair,map_mul,map_mul,r.neg_a,r.neg_b,neg_mul,neg_mul,
    mul_neg,mul_neg,mul_left_comm r.a r.b,mul_left_comm r.a r.b]

variable (P : r.Axes)
include P
theorem generated (z : W.D) (hz : W.bd z = 0) : ∃ c : r.base, z = Y.delta c.val := by
  obtain ⟨y,t,e,h⟩ := Y.kernel_form z hz
  obtain ⟨c,hc,fc⟩ := Reflection.syzygy P h
  have a : r.σ c=c := by
    have f := r.skew t
    rw [fc,map_neg,map_mul,r.neg_a,neg_mul,neg_neg,neg_neg] at f
    exact P.inj f
  refine ⟨⟨c,a⟩,?_⟩
  change _ = Y.delta c
  rw [e,hc,fc,Y.brN,delta,sub_eq_add_neg]

#print axioms generated
#print axioms cycle
end Auslander
end HigherReconstruction.ResidueDual.Node
