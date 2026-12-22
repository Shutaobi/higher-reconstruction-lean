import HigherReconstruction.PairedExteriorReduction

namespace HigherReconstruction.CompletedReductionBase
open CompletedDiagonalOperators KoszulExteriorCone ExteriorCoordinates PairedExteriorReduction

noncomputable section

section Generic

variable {R T V : Type*} [CommRing R] [CommRing T] [AddCommGroup V] [Module R V]

abbrev ScalarExt (T : Type*) [CommRing T] := Ext T (Fin 0 → T)

def scalarProj (f : R →+* T) : Ext R V →+ ScalarExt T :=
  ((algebraMap T (ScalarExt T)).comp (f.comp aug.toRingHom)).toAddMonoidHom

theorem scalarProj_apply (f : R →+* T) (x : Ext R V) :
    scalarProj f x = algebraMap T (ScalarExt T) (f (aug x)) := rfl

/-- Extend the augmentation of an exact pure Koszul complex along the
given coefficient quotient, keeping no target exterior directions. -/
def scalarReduction (f : R →+* T) (hf : Function.Surjective f) (a : Module.Dual R V)
    (A : Ideal R) (hA : RingHom.ker f = A) (h : ExactIn a A) :
    Reduction f (contract a) (contract (0 : Module.Dual T (Fin 0 → T))) where
  proj := scalarProj f
  scalar r x := by
    rw [scalarProj_apply, scalarProj_apply, map_smul, smul_eq_mul, map_mul, map_mul,
      Algebra.smul_def]
  chain x := by
    have hz : f (aug (contract a x)) = 0 := by
      change aug (contract a x) ∈ RingHom.ker f
      rw [hA]
      exact h.boundaries x
    rw [scalarProj_apply, hz]
    simp only [map_zero, LinearMap.zero_apply]
  onto z := by
    obtain ⟨r, hr⟩ := hf (exteriorZero T (Fin 0 → T) z)
    refine ⟨algebraMap R (Ext R V) r, ?_⟩
    rw [scalarProj_apply, show aug (algebraMap R (Ext R V) r) = r from aug.commutes r,
      hr, Algebra.algebraMap_eq_smul_one]
    exact (exterior_eq_smul_one T (Fin 0 → T) z).symm
  kernel_exact x hx hq := by
    rw [scalarProj_apply] at hq
    have h0 : f (aug x) = 0 := by
      apply (ExteriorAlgebra.algebraMap_leftInverse (Fin 0 → T)).injective
      rw [hq, map_zero]
    have ha : aug x ∈ A := by rw [← hA]; exact h0
    obtain ⟨y, hy⟩ := h.lift_cycle x hx ha
    let t : Ext R V := algebraMap R (Ext R V) (aug y)
    have ht : aug t = aug y := aug.commutes _
    have hdt : contract a t = 0 :=
      CliffordAlgebra.contractLeft_algebraMap (0 : QuadraticForm R V) a _
    refine ⟨y - t, ?_, ?_⟩
    · rw [map_sub, hy, hdt, sub_zero]
    · rw [scalarProj_apply, map_sub, ht, sub_self, map_zero, map_zero]

end Generic

#print axioms scalarReduction

end
end HigherReconstruction.CompletedReductionBase
