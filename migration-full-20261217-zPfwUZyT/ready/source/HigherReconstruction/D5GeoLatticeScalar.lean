import HigherReconstruction.D5GeoLatticeRank

/-!
The intersection of a scalar line with the integral lattice is
the line over O provided its generator survives in the closed fibre.
No Galois-descent or matrix-unit descent assumption is needed.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace GenericRank
open ResidueDual ResidueDual.Series Odd
open scoped TensorProduct
universe u
variable {K F R : Type u} [Field K] [Field F] [Algebra (O K) F]

namespace Lattice
variable {M Z ι : Type u} [AddCommGroup M] [Module K M] [Module (O K) M]
    [IsScalarTower K (O K) M] [AddCommGroup Z] [Module F Z] [Module (O K) Z]
    [IsScalarTower (O K) F Z] [Fintype ι]
    (f : M →ₗ[O K] Z) (d : Rec K M ι)

omit [IsScalarTower K (O K) M] in
theorem unit_coordinate (g : ι → O K)
    (pr : ¬ ∃ x, d.combine g=(PowerSeries.X:O K) • x) : ∃ i, IsUnit (g i) := by
  by_contra! h
  have dv (i : ι) : PowerSeries.X ∣ g i := by
    apply PowerSeries.X_dvd_iff.mpr
    by_contra hn
    exact h i (unit_of_nonzero _ (by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hn))
  choose w hw using fun i => dv i
  exact pr ⟨d.combine w,by rw [← map_smul]; exact congrArg d.combine (funext hw)⟩

variable [Module.Finite K (M ⧸ atX K M)]
    (sep : Separated K M) (inj : Function.Injective (algebraMap (O K) F))
    (span : ⊤ ≤ Submodule.span F (Set.range f))
    (card : Module.finrank K (M ⧸ atX K M) = Module.finrank F Z)
include sep inj span card

theorem regular (x : M) (h : (PowerSeries.X:O K) • x=0) : x=0 := by
  have hf := (free_and_inj f sep inj span card).2
  apply hf
  have ht : algebraMap (O K) F PowerSeries.X ≠ 0 :=
    (map_ne_zero_iff _ inj).mpr PowerSeries.X_ne_zero
  have hx := congrArg f h
  rw [map_smul,map_zero,← IsScalarTower.algebraMap_smul F] at hx
  rw [map_zero]
  exact (smul_eq_zero.mp hx).resolve_left ht

theorem scalar (x y : M) (pr : ¬ ∃ z, y=(PowerSeries.X:O K) • z)
    (c : F) (h : f x=c • f y) : ∃ r : O K, x=r • y := by
  let b := Module.Free.chooseBasis K (M ⧸ atX K M)
  obtain ⟨p,_⟩ := exists_lift b
  have li := independent f p sep span ((Module.finrank_eq_card_basis b).symm.trans card)
  obtain ⟨g,rfl⟩ := p.onto sep x
  obtain ⟨q,rfl⟩ := p.onto sep y
  obtain ⟨i,u⟩ := unit_coordinate p q pr
  obtain ⟨v,hv⟩ := u.exists_right_inv
  have e : algebraMap (O K) F (g i*v) = c := by
    rw [map_mul,read f p li g q c h i,mul_assoc,← map_mul,hv,map_one,mul_one]
  refine ⟨g i*v,(free_and_inj f sep inj span card).2 ?_⟩
  rw [h,map_smul,← IsScalarTower.algebraMap_smul F (g i*v),e]

end Lattice

end GenericRank
end HigherReconstruction.D5Contact.Formal.Geometry
