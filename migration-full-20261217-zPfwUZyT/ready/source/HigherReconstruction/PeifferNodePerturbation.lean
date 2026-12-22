import HigherReconstruction.PeifferNodeResidualMatch
import HigherReconstruction.PeifferNodeSingular

/-! # A nonisolated w²−uv+h(s) must have identically zero residual potential

The local-square test gives u,v and w by differentiating in those
directions only. The *equation*, not a derivative, then puts h(s) in p. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Sing
open D5Contact.Formal.Geometry.Height SeriesRing PowerSeries Residual
universe u
variable {k : Type u} [Field k] (h : O k)

def dw (k : Type u) [Field k] : Diff (Ambient k) := Diff.outside (Triple k)

theorem u_perturbed : (du k).toAddMonoidHom (perturbed h) = - C (C X) := by
  change (du k).toAddMonoidHom (F k + C (C (C h))) = _
  rw [map_add,u_component,du,Diff.inside_C,Diff.outside_C,map_zero,add_zero]

theorem v_perturbed : (dv k).toAddMonoidHom (perturbed h) = - C X := by
  change (dv k).toAddMonoidHom (F k + C (C (C h))) = _
  rw [map_add,v_component,dv,Diff.inside_C,Diff.inside_C,Diff.outside_C,map_zero,map_zero,add_zero]

theorem w_perturbed : (dw k).toAddMonoidHom (perturbed h) = 2 * X := by
  change (dw k).toAddMonoidHom (F k + C (C (C h))) = _
  rw [formula,map_add,map_sub,Diff.prod,Diff.prod,dw,Diff.outside_X,Diff.outside_C,
    Diff.outside_C,Diff.outside_C,zero_mul,mul_zero,one_mul,mul_one,zero_add,sub_zero,
    add_zero,two_mul]

theorem perturbed_ne : perturbed h ≠ 0 := by
  intro eq
  have e := v_perturbed h
  rw [eq,map_zero,eq_neg_iff_add_eq_zero,zero_add] at e
  have z := congrArg constantCoeff e
  rw [constantCoeff_C,map_zero] at z
  exact X_ne_zero z

theorem transverse_at [NeZero (2:k)] {p : Ideal (Ambient k)} (hp : p.IsPrime)
    (eq : perturbed h ∈ p) (f : At p (p^2) (perturbed h)) :
    C X ∈ p ∧ C (C X) ∈ p ∧ X ∈ p ∧ C (C (C h)) ∈ p := by
  have a := (dv k).at_square hp eq f
  have b := (du k).at_square hp eq f
  have c := (dw k).at_square hp eq f
  rw [v_perturbed] at a
  rw [u_perturbed] at b
  rw [w_perturbed] at c
  have v := p.neg_mem_iff.mp b
  have u := p.neg_mem_iff.mp a
  have w : X ∈ p := by
    refine (hp.mem_or_mem c).resolve_left ?_
    have t := (isUnit_iff_ne_zero.mpr (NeZero.ne (2:k))).map (algebraMap k (Ambient k))
    rw [map_ofNat] at t
    exact fun hh => hp.ne_top (p.eq_top_of_isUnit_mem hh t)
  refine ⟨u,v,w,?_⟩
  change F k + C (C (C h)) ∈ p at eq
  rw [formula] at eq
  exact (p.add_mem_iff_right (p.sub_mem (p.mul_mem_right _ w) (p.mul_mem_right _ u))).mp eq

#print axioms transverse_at
#print axioms perturbed_ne
end HigherReconstruction.ResidueDual.Node.Sing

