import HigherReconstruction.PeifferPSInner
import HigherReconstruction.PeifferNodeEquation

/-! # The hypersurface Jacobian test at arbitrary primes
The criterion here is exact membership in the localized square;
no smoothness theorem is incorporated in this computation. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Sing
open D5Contact.Formal.Geometry.Height SeriesRing PowerSeries Division
universe u
variable {k : Type u} [Field k]

abbrev Ambient (k : Type u) [Field k] := PowerSeries (Triple k)

def F (k : Type u) [Field k] : Ambient k := relation X
def du (k : Type u) [Field k] : Diff (Ambient k) := (Diff.outside (PowerSeries (O k))).inside
def dv (k : Type u) [Field k] : Diff (Ambient k) := (Diff.outside (O k)).inside.inside

theorem formula (k : Type u) [Field k] :
    F k = X*X - C X*C (C X) := by
  unfold F relation uv
  rw [map_mul]

theorem u_component : (du k).toAddMonoidHom (F k) = - C (C X) := by
  unfold du
  rw [formula,map_sub,Diff.prod,Diff.prod,Diff.inside_X,Diff.inside_C,Diff.inside_C,
    Diff.outside_X,Diff.outside_C,map_one,map_zero,zero_mul,mul_zero,mul_zero,
    zero_add,add_zero,one_mul,zero_sub]

theorem v_component : (dv k).toAddMonoidHom (F k) = - C X := by
  unfold dv
  rw [formula,map_sub,Diff.prod,Diff.prod,Diff.inside_X,Diff.inside_C,Diff.inside_C,
    Diff.inside_X,Diff.inside_C,Diff.outside_X,map_zero,map_one,map_one,
    zero_mul,mul_zero,zero_mul,mul_one,zero_add,zero_add,zero_sub]

theorem criterion {p : Ideal (Ambient k)} (hp : p.IsPrime) (eq : F k ∈ p) :
    At p (p^2) (F k) ↔ C X ∈ p ∧ C (C X) ∈ p := by
  constructor
  · intro h
    have y := (du k).at_square hp eq h
    have x := (dv k).at_square hp eq h
    rw [u_component] at y
    rw [v_component] at x
    exact ⟨p.neg_mem_iff.mp x,p.neg_mem_iff.mp y⟩
  · rintro ⟨u,v⟩
    have w : X ∈ p := by
      apply hp.mem_of_pow_mem 2
      rw [pow_two]
      rw [formula] at eq
      exact (p.sub_mem_iff_left (p.mul_mem_right _ u)).mp eq
    refine ⟨1,hp.one_notMem,?_⟩
    rw [one_mul,formula,pow_two]
    exact (p*p).sub_mem (Ideal.mul_mem_mul w w) (Ideal.mul_mem_mul u v)

#print axioms criterion
end HigherReconstruction.ResidueDual.Node.Sing
