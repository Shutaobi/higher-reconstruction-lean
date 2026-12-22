import HigherReconstruction.PeifferKoszulLift

/-! # The one-dimensional sign module and its skew normalization -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open FiniteQuotient MulOpposite
universe u
variable {k S Λ F : Type u} [Field k] [CommRing S] [Algebra k S]
  [Ring Λ] [Algebra k Λ] {r : Reflection k S} {W : IdempotentWords k Λ}
  [AddCommGroup F] [Module k F] [Module S F]

open PowerSeries

namespace Reflection
variable (r : Reflection k S)

def signSemi : Semi r S where
  τ := -r.σ.toLinearMap
  sq x := by
    change -r.σ (-r.σ x) = x
    rw [map_neg,r.involutive x,neg_neg]
  twist c x := by
    change -r.σ (c*x) = r.σ c*(-r.σ x)
    rw [map_mul,mul_neg]

variable {r} [NeZero (2:k)]
theorem orient_sign (P : r.Axes) (stable : r.σ r.axisVar = r.axisVar) :
    r.signSemi.Oriented (ops P) where
  odd_x x := by
    change -r.σ (r.a*x) = -(r.a*(-r.σ x))
    rw [map_mul,r.neg_a,mul_neg,neg_mul]
  odd_y x := by
    change -r.σ (r.b*x) = -(r.b*(-r.σ x))
    rw [map_mul,r.neg_b,mul_neg,neg_mul]
  even_z x := by
    change -r.σ (r.axisVar*x) = r.axisVar*(-r.σ x)
    rw [map_mul,stable,mul_neg]

omit [NeZero (2:k)] in
theorem stable_axis (k : Type u) [Field k] :
    (reflection k).σ (reflection k).axisVar = (reflection k).axisVar := by
  change negBoth k (C (C X)) = C (C X)
  rw [neg_C,rescale_constant]

end Reflection

namespace Auslander
variable (Y : Auslander W r) (V : Type u) [AddCommGroup V] [Module k V] [Module Λᵐᵒᵖ V]

def AtSign : Prop := ∀ (b : Λᵐᵒᵖ) (v : V), b • v = Y.signPoint b • v

variable {V} (hv : Y.AtSign V)

theorem at_z : Y.signPoint (op Y.z) = -1 := by
  change constantCoeff (Y.sign Y.z) = _
  rw [Y.sign_z,map_neg,map_one]

def signMap (v : V) : S →+ V where
  toFun x := r.originMap x • v
  map_zero' := by rw [map_zero,zero_smul]
  map_add' x y := by rw [map_add,add_smul]

include hv in
theorem sign_linear (v : V) (a x : S) :
    signMap (r:=r) v (a • x) = Y.coefficients a • signMap (r:=r) v x := by
  change r.originMap (a*x) • v = Y.coefficients a • (r.originMap x • v)
  rw [map_mul,mul_smul,hv,Y.point_coeff]

include hv in
theorem sign_twist (v : V) (x : S) :
    signMap (r:=r) v (r.signSemi.τ x) = op Y.z • signMap (r:=r) v x := by
  change r.originMap (-r.σ x) • v = op Y.z • (r.originMap x • v)
  have he : r.originMap (r.σ x) = r.originMap x := congrArg constantCoeff (r.invariant x)
  rw [map_neg,he,hv,Y.at_z,neg_one_smul,neg_smul]

def signHom (v : V) :
    letI := Y.skewAction r.signSemi
    S →ₗ[Λᵐᵒᵖ] V :=
  Y.towards r.signSemi (signMap (r:=r) v) (Y.sign_linear hv v) (Y.sign_twist hv v)

variable [NeZero (2:k)]
def signAug (P : r.Axes) (v : V) (nv : v ≠ 0) (gen : ∀ x : V, ∃ c : k, c • v = x) :
    Semi.Augmentation Y r.signSemi (Reflection.ops P) V where
  p := signMap (r:=r) v
  linear := Y.sign_linear hv v
  sign := Y.sign_twist hv v
  onto x := by
    obtain ⟨c,e⟩ := gen x
    obtain ⟨z,rfl⟩ := r.origin_surjective c
    exact ⟨z,e⟩
  ker x := by
    change r.originMap x • v = 0 ↔ _
    rw [smul_eq_zero,or_iff_left nv,r.origin_ker]
    exact ⟨fun ⟨u,w,b,e⟩ => ⟨(u,w,b),e⟩,fun ⟨⟨u,w,b⟩,e⟩ => ⟨u,w,b,e⟩⟩

#print axioms signHom
#print axioms signAug
end Auslander
end HigherReconstruction.ResidueDual.Node
