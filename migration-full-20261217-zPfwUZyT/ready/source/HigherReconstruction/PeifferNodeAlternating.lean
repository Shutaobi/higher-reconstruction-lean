import HigherReconstruction.PeifferNodeCycles
import HigherReconstruction.PeifferNodeBeta

/-! # Computing ker ∂, II: the alternating generator has exactly the axis as coefficient ring -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u
variable {k S Λ : Type u} [Field k] [CommRing S] [Algebra k S] [Ring Λ] [Algebra k Λ]
open scoped TensorProduct

namespace Auslander
variable {r : Reflection k S} {W : IdempotentWords k Λ} (Y : Auslander W r)
variable [NeZero (2:k)]
open Reflection

omit [NeZero (2:k)] in
theorem delta_add (c d : S) : Y.delta (c+d)=Y.delta c+Y.delta d := by
  simp only [delta,mul_add,Y.brR]
  abel

theorem delta_odd (x v : S) (h : r.σ v = -v) : Y.delta (v*x) = 0 := by
  rw [delta,←mul_assoc,←mul_assoc,←Y.bal' _ _ _ (r.even_product r.neg_b h),
    ←Y.bal' _ _ _ (r.even_product r.neg_a h),mul_comm _ r.a,
    ←mul_assoc,mul_comm r.a r.b,mul_assoc,mul_comm r.b (r.a*v),sub_self]

theorem delta_support (c : S) (h : r.eval c=0) : Y.delta c=0 := by
  obtain ⟨x,y,e⟩ := r.kernel c h
  rw [e,delta_add,delta_odd _ _ _ r.neg_a,delta_odd _ _ _ r.neg_b,add_zero]

theorem line_lifts (r : Reflection k S) (x : O k) : ∃ c : r.base, r.eval c.val=x := by
  obtain ⟨⟨u,v⟩,h⟩ := r.split.surjective (r.embed x)
  have g := congrArg r.eval h
  rw [r.split_apply,map_add,r.restrict_anti,r.cancel,add_zero] at g
  exact ⟨u,g⟩

variable (P : r.Axes)

theorem β_br (x y : S) : Y.β P (Y.br x y) = (jet P x).1 * (jet P y).2 := Y.β_apply P x y

theorem β_delta (c : r.base) : Y.β P (Y.delta c.val) = r.eval c.val := by
  rw [delta,map_sub,Y.β_br,Y.β_br,mul_comm r.b c.val,jet_fixed P c,jet_a,jet_b]
  change 1*(r.eval c.val*1)-0*_ = _
  rw [one_mul,mul_one,zero_mul,sub_zero]

def projection : LinearMap.ker W.bd →ₗ[k] O k := (Y.β P).comp (LinearMap.ker W.bd).subtype

theorem precise : Function.Bijective (Y.projection P) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro z h
    change Y.β P z.val = 0 at h
    obtain ⟨c,e⟩ := Y.generated P z.val z.property
    rw [e,Y.β_delta] at h
    rw [Submodule.mem_bot]
    exact Subtype.ext (e.trans (Y.delta_support _ h))
  · intro x
    obtain ⟨c,h⟩ := line_lifts r x
    exact ⟨⟨Y.delta c.val,Y.cycle c.val⟩,(Y.β_delta P c).trans h⟩

def odd : LinearMap.ker W.bd ≃ₗ[k] O k := LinearEquiv.ofBijective _ (Y.precise P)

def lower : W.fragment.Hminus ≃ₗ[k] O k := W.fragment.identify.trans (Y.odd P)

theorem generator :
    Y.odd P ⟨Y.delta 1,Y.cycle 1⟩ = 1 := (Y.β_delta P 1).trans (map_one r.eval)

#print axioms lower
#print axioms generator
end Auslander
end HigherReconstruction.ResidueDual.Node
