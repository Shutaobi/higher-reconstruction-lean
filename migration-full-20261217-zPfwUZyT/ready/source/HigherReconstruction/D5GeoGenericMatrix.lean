import HigherReconstruction.D5GeoRankSides
import HigherReconstruction.D5GeoEndCenter
import HigherReconstruction.D5GeoScalarDescent

/-!
The matrix statement is *over a field extension*.  The two free
summands, their comparison with specializations, the odd lattice
rank and the centre over the original generic field follow here.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace GenericRank
open ResidueDual ResidueDual.Series Odd
open scoped TensorProduct
universe u
variable {K F R : Type u} [Field K] [Field F] [Algebra (O K) F]
    [Ring R] [Algebra (O K) R]

open Moment.MOV
variable {M : Type u} [AddCommGroup M] [Module F M] [Module.Finite F M]
  (j : (F ⊗[O K] R) ≃ₐ[F] Module.End F M)
  {e : R}

omit [Module.Finite F M] in
theorem image_full :
    ⊤ ≤ Submodule.span F (Set.range (fun x : R => j (1 ⊗ₜ[O K] x))) := by
  intro y hy
  clear hy
  obtain ⟨z,rfl⟩ := j.surjective y
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ h h' => rw [map_add]; exact Submodule.add_mem _ h h'
  | tmul c x =>
    have eq : c ⊗ₜ[O K] x = c • ((1:F) ⊗ₜ[O K] x) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [eq,map_smul]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨x,rfl⟩)

variable [Algebra K R] [IsScalarTower K (O K) R] [Module.Finite K (R ⧸ atX K R)]
    {S : Type u} [Ring S] [Algebra K S] [Module.Finite K S]

theorem consequences (s : Separated K R) (inj : Function.Injective (algebraMap (O K) F))
    (idem : e*e=e) (seven : Module.finrank F M=7)
    (two : Module.finrank F (LinearMap.range (j (1 ⊗ₜ[O K] e)))=2)
    (f : R →ₐ[K] S) (onto : Function.Surjective f)
    (ker : ∀ x, f x=0 ↔ ∃ y, (PowerSeries.X:O K) • y=x)
    (r : Module.finrank K (out K (f e))=14) (l : Module.finrank K (into K (f e))=14) :
    Fintype.card (build s).I=49 ∧ Module.Free (O K) (out (O K) e) ∧
    Module.Free (O K) (into (O K) e) ∧ Odd.Row K e ∧ GenericallyScalar K e := by
  letI : Algebra (O K) (Module.End F M) := Algebra.compHom _ (algebraMap (O K) F)
  letI : IsScalarTower (O K) F (Module.End F M) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ι : R →ₐ[O K] Module.End F M :=
    (j.toAlgHom.restrictScalars (O K)).comp Algebra.TensorProduct.includeRight
  have idι : ι e * ι e=ι e := by rw [← map_mul,idem]
  have sp : ⊤ ≤ Submodule.span F (Set.range ι) := image_full j
  have ne : e ≠ 0 := by
    intro h
    rw [h,TensorProduct.tmul_zero,map_zero,LinearMap.range_zero] at two
    simp at two
  obtain ⟨a,b,c⟩ := EndSpace.dimensions (ι e) idι seven two
  obtain ⟨fre,row,scale⟩ := out_all e ι idem f onto ker s inj sp ne (r.trans b.symm)
  have ht : algebraMap (O K) F PowerSeries.X ≠ 0 :=
    (map_ne_zero_iff _ inj).mpr PowerSeries.X_ne_zero
  refine ⟨(dimension s ht).symm.trans (j.toLinearEquiv.finrank_eq.trans a),fre,
    into_free e ι idem f onto ker s inj sp (l.trans c.symm),row,scalar_corner s row ?_⟩
  intro x hx
  obtain ⟨v,hv⟩ := EndSpace.central _ idι _ (central_image ι sp idem hx)
  exact scale x hx.1.1 v hv

end GenericRank
end HigherReconstruction.D5Contact.Formal.Geometry
