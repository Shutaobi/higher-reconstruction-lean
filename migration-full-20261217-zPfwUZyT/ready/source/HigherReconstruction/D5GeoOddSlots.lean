import HigherReconstruction.D5GeoOddGenerate

/-!
Compute the exact closed-fibre dimension of the odd lattice from
duality. No assertion on a rank of Ext or on the absence of torsion
in the full even algebra enters this dimension argument.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
universe u
variable {K R S W W' : Type u} [Field K]
    [Ring R] [Algebra K R] [Ring S] [Algebra K S]
    [Ring W] [Algebra K W] [Ring W'] [Algebra K W']
    {X : Fold K R W} {Y : Fold K S W'} {φ : R ≃ₐ[K] S}

open ResidueDual ResidueDual.Series PowerSeries
namespace Dual

def heads (K ι : Type u) [Field K] : (ι → O K) →ₗ[K] (ι → K) where
  toFun f i := PowerSeries.coeff 0 (f i)
  map_add' f g := funext fun i => map_add (PowerSeries.coeff 0) (f i) (g i)
  map_smul' c f := funext fun i => map_smul (PowerSeries.coeff 0) c (f i)

theorem head_dim (K ι : Type u) [Field K] [Fintype ι] :
    Module.finrank K ((ι → O K) ⧸ atX K (ι → O K)) = Fintype.card ι := by
  have surj : Function.Surjective (heads K ι) := by
    intro f
    refine ⟨fun i => PowerSeries.C (f i),?_⟩
    funext i
    exact (coeff_zero_eq_constantCoeff_apply _).trans (constantCoeff_C (f i))
  have eq : atX K (ι → O K) = LinearMap.ker (heads K ι) := by
    ext f
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨g,rfl⟩
      funext i
      change PowerSeries.coeff 0 ((PowerSeries.X : O K) * g i) = 0
      rw [coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_X,zero_mul]
    · intro h
      have dv (i : ι) : PowerSeries.X ∣ f i :=
        X_dvd_iff.mpr ((coeff_zero_eq_constantCoeff_apply _).symm.trans (congrFun h i))
      choose g hg using fun i => (dv i)
      exact ⟨g,funext fun i => (hg i).symm⟩
  rw [eq,((heads K ι).quotKerEquivOfSurjective surj).finrank_eq,Module.finrank_pi]

variable [Algebra (O K) R] [IsScalarTower K (O K) R] [Module.Finite K (R ⧸ atX K R)]
    (p : Dual X) (s : Separated K R)

def evaluation : (R →ₗ[O K] O K) ≃ₗ[O K] ((build s).I → O K) :=
  preEquiv.symm.trans ((build s).basis.constr (O K)).symm

def oddSlots : X.B ≃ₗ[K] ((build s).I → O K) :=
  (p.frame s).trans ((evaluation s).restrictScalars K)

theorem slots_scalar (r : O K) (b : X.B) :
    p.oddSlots s (X.L (algebraMap (O K) R r) b) = r • p.oddSlots s b := by
  change evaluation s (p.frame s _) = r • evaluation s (p.frame s b)
  rw [frame_scalar,map_smul]

include p in
theorem generate {Y : Fold K S W'} {ρ : Fold.Special X Y}
    (d : ρ.Realizes (algebraMap (O K) R PowerSeries.X)) {w : W} (hw : w ∈ X.B)
    (dim : Fintype.card (build s).I ≤ Module.finrank K ((X.sandwiches w).map ρ.r.toLinearMap)) :
    X.B ≤ X.sandwiches w := by
  refine Fold.entire (p.oddSlots s) (p.slots_scalar s) d hw ?_
  rwa [head_dim]

end Dual

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
