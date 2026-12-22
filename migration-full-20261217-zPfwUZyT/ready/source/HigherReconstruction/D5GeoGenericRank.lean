import HigherReconstruction.D5GeoOddSlots

/-!
The cardinal entering odd generation is the actual dimension of
the generic fibre of the even algebra, also after a scalar extension.
Tensor annihilates the entire t-power torsion, and the reduced model
is finite free. No generic flatness of the original algebra is needed.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace GenericRank
open ResidueDual ResidueDual.Series Odd
open scoped TensorProduct
universe u
variable {K F R : Type u} [Field K] [Field F] [Algebra (O K) F]
    [Ring R] [Algebra (O K) R]

theorem zero_after {x : R} (t : algebraMap (O K) F PowerSeries.X ≠ 0) (c : F)
    (n : ℕ) (h : (PowerSeries.X : O K)^n • x=0) : c ⊗ₜ[O K] x = 0 := by
  have a := pow_ne_zero n t
  have e : c = (PowerSeries.X:O K)^n • ((algebraMap (O K) F PowerSeries.X ^ n)⁻¹*c) := by
    rw [Algebra.smul_def,map_pow,← mul_assoc,mul_inv_cancel₀ a,one_mul]
  rw [e,TensorProduct.smul_tmul,h,TensorProduct.tmul_zero]

theorem splitting {ι : Type u} (b : Module.Basis ι (O K) (Red K R)) :
    ∃ g : Red K R →ₗ[O K] R, ∀ y, Dual.quotient K R (g y) = y := by
  classical
  choose w hw using fun i => Ideal.Quotient.mkₐ_surjective (O K) (torsion K R) (b i)
  let g : Red K R →ₗ[O K] R := b.constr (O K) w
  have eq : (Dual.quotient K R).toLinearMap.comp g = LinearMap.id := by
    apply b.ext
    intro i
    change Dual.quotient K R (b.constr (O K) w (b i))=b i
    rw [Module.Basis.constr_basis]
    exact hw i
  exact ⟨g,fun y => DFunLike.congr_fun eq y⟩

theorem bijective {ι : Type u} (b : Module.Basis ι (O K) (Red K R))
    (t : algebraMap (O K) F PowerSeries.X ≠ 0) :
    Function.Bijective ((Dual.quotient K R).toLinearMap.baseChange F) := by
  obtain ⟨g,hg⟩ := splitting b
  let q := (Dual.quotient K R).toLinearMap
  refine Function.bijective_iff_has_inverse.mpr ⟨g.baseChange F,?_,?_⟩
  · intro z
    change g.baseChange F (q.baseChange F z) = z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]
    | add _ _ h h' => rw [map_add,map_add,h,h']
    | tmul c x =>
      rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,← sub_eq_zero,← TensorProduct.tmul_sub]
      have he : q (g (q x) - x)=0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr (hg (q x))
      obtain ⟨n,h⟩ := (qzero (k:=K) _).mp he
      exact zero_after t c n h
  · intro z
    change q.baseChange F (g.baseChange F z) = z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]
    | add _ _ h h' => rw [map_add,map_add,h,h']
    | tmul c x =>
      rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul]
      exact congrArg (fun y => c ⊗ₜ[O K] y) (hg x)

theorem dimension [Algebra K R] [IsScalarTower K (O K) R] [Module.Finite K (R ⧸ atX K R)]
    (s : Separated K R) (t : algebraMap (O K) F PowerSeries.X ≠ 0) :
    Module.finrank F (F ⊗[O K] R) = Fintype.card (build s).I := by
  let E := LinearEquiv.ofBijective _ (bijective (build s).basis t)
  rw [E.finrank_eq]
  exact Module.finrank_eq_card_basis ((build s).basis.baseChange F)

end GenericRank
end HigherReconstruction.D5Contact.Formal.Geometry
