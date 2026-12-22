import HigherReconstruction.DiagonalBRTVSYStalkStalkBounded

/-! The actual native bounded stalks, for any coherent module labels,
have no homogeneous arrows off degree zero. In degree zero every
homogeneous family is exactly the same ordinary map read at degree zero.
This uses the original bounded Hom differential and the original stalk.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded
open BoundedCoh
universe u
variable {R : Type u} [CommRing R] {M N : Coh R}

theorem actualStalkHom_nonzero_eq_zero31 (q : ℤ) (hq : q ≠ 0)
    (f : Homogeneous (object M) (object N) q) : f = 0 := by
  funext i
  apply LinearMap.ext
  intro x
  by_cases hi : i = 0
  · subst i
    have ht : target 0 q ≠ 0 := by simpa only [target_eq, zero_add] using hq
    exact (StalkComplex.nonzero_degree_trivial N (target 0 q) ht).elim _ _
  · have hx : x = 0 := (StalkComplex.nonzero_degree_trivial M i hi).elim _ _
    subst x
    exact map_zero (f i)

theorem actualStalkHom_ordinary_read31 (f : Homogeneous (object M) (object N) 0) :
    (ordinary (f 0)).val = f := by
  funext i
  by_cases hi : i = 0
  · subst i
    exact ordinary_zero (f 0)
  · apply LinearMap.ext
    intro x
    have hx : x = 0 := (StalkComplex.nonzero_degree_trivial M i hi).elim _ _
    subst x
    exact (map_zero ((ordinary (f 0)).val i)).trans (map_zero (f i)).symm

theorem actualStalkHom_delta_zero31 (q : ℤ) (f : Homogeneous (object M) (object N) q) :
    delta q f = 0 := by
  by_cases hq : q=0
  · subst q
    have hf := actualStalkHom_ordinary_read31 f
    exact (congrArg (delta 0) hf).symm.trans (ordinary (f 0)).property
  · rw [actualStalkHom_nonzero_eq_zero31 q hq f]
    exact map_zero (differential q)

#print axioms actualStalkHom_nonzero_eq_zero31
#print axioms actualStalkHom_ordinary_read31
#print axioms actualStalkHom_delta_zero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.StalkBounded
end
