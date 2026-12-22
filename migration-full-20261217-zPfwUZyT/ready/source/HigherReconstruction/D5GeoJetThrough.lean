import HigherReconstruction.PeifferContactEquiv
import HigherReconstruction.HHBarCharHExtPolarOrder

/-! Order-r contact with honest coordinate changes. Only the equation,
not the automorphisms or the units, is required modulo m^(r+1).
The split lifting below works for every r. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries Axis.Residual Axis.Residual.Small
open scoped Classical
universe u
variable {k I J W : Type u} [Field k]
set_option maxHeartbeats 1400000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 165000

def Through (n : ℕ) (h : MvPowerSeries I k) (g : MvPowerSeries J k) : Prop :=
  ∃ (e : MvPowerSeries I k ≃ₐ[k] MvPowerSeries J k) (u : MvPowerSeries J k),
    IsUnit u ∧ e h - u*g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^(n+1)

namespace Through
variable {n : ℕ} {h : MvPowerSeries I k} {g : MvPowerSeries J k} {z : MvPowerSeries W k}

theorem of_contact (n : ℕ) (p : Contact h g) : Through n h g := by
  obtain ⟨e,u,s,a⟩ := p
  exact ⟨e,u,s,by rw [a,sub_self];exact Ideal.zero_mem _⟩

theorem maps [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : MvPowerSeries I k →ₐ[k] MvPowerSeries J k)
    (t : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^n) :
    f h ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^n := by
  refine map_order f.toRingHom ?_ t
  exact fun i => (constant_map f (X i)).trans (constantCoeff_X i)

theorem trans [Fintype J] [DecidableEq J] [Fintype W] [DecidableEq W]
    (p : Through n h g) (q : Through n g z) : Through n h z := by
  obtain ⟨a,u,s,ha⟩ := p
  obtain ⟨b,v,t,hb⟩ := q
  refine ⟨a.trans b,b u*v,(s.map b).mul t,?_⟩
  have c := maps b.toAlgHom ha
  rw [AlgEquiv.coe_algHom,map_sub,map_mul] at c
  have d := Ideal.add_mem _ c (Ideal.mul_mem_left _ (b u) hb)
  rw [mul_sub,sub_add_sub_cancel,← mul_assoc] at d
  exact d

end Through

namespace Split
variable {U V : Type u} [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype U] [DecidableEq U] [Fintype V]
    (A : Split k I J) (B : Split k U V)

theorem project_error (f : V ↪ J)
    (e : MvPowerSeries A.residual k ≃ₐ[k] MvPowerSeries B.residual k)
    (r : (MvPowerSeries B.residual k)ˣ) (o : A.o.isSome = B.o.isSome) :
    A.project B f e r A.potential - B.inc ((r : MvPowerSeries B.residual k)^2) * B.potential =
      B.inc (e A.h - (r : MvPowerSeries B.residual k)^2 * B.h) := by
  have q : A.project B f e r (quadratic k A.o) =
      B.inc ((r : MvPowerSeries B.residual k)^2) * quadratic k B.o :=
    A.motion_quad B (chooseSlot f) e _ o
  change A.project B f e r ((∑ j, X (A.y j) * X (A.w j)) + quadratic k A.o + A.inc A.h) -
    B.inc ((r : MvPowerSeries B.residual k)^2) *
      ((∑ i, X (B.y i) * X (B.w i)) + quadratic k B.o + B.inc B.h) = _
  rw [map_add,map_add,project_pairs,q,project_base,mul_add,mul_add,
    add_sub_add_left_eq_sub,map_sub,map_mul]

variable [CharZero k]
theorem extend_through {n : ℕ} (roots : HHPrimitive.Block.RootCondition k)
    (o : A.o.isSome = B.o.isSome) (h : Through n A.h B.h)
    (count : Fintype.card J = Fintype.card V) :
    Through n A.potential B.potential := by
  obtain ⟨φ,u,hu,m⟩ := h
  obtain ⟨t,ht⟩ := sqrt_unit roots u hu
  obtain ⟨g⟩ := Fintype.card_eq.mp count.symm
  let F := A.project B g.toEmbedding φ t
  have b : Function.Bijective F := A.disk_bijective B g.toEmbedding φ t o g.surjective
  refine ⟨AlgEquiv.ofBijective F b,B.inc u,hu.map B.inc,?_⟩
  rw [←ht] at m ⊢
  have v := Through.maps B.inc m
  rw [←A.project_error B g.toEmbedding φ t o] at v
  exact v

end Split
end HigherReconstruction.Characteristic.K.HExt.Polar
