import HROriginalKMD5GenericGeometricCompletionSemantics

/-! The extended maximal ideal is the kernel of the actual residue
on the coefficient tensor.  This is a ring-level uniqueness check on
both original tensor legs; independently of the finite-jet comparison,
it makes the completion ideal exactly the geometric point. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)
universe u
variable (F L R : Type u) [Field F] [Field L] [CommRing R]
variable [Algebra F L] [Algebra F R] (f : R →ₐ[F] F)

def geometricTensorResidueRead : (L ⊗[F] R) →ₐ[L] L :=
  Algebra.TensorProduct.lift (AlgHom.id L L) ((Algebra.ofId F L).comp f)
    (fun x y => mul_comm x (algebraMap F L (f y)))

theorem geometricTensorResidueRead_left (a : L) :
    geometricTensorResidueRead F L R f ((includeLeft : L →ₐ[L] L ⊗[F] R) a) = a :=
  (geometricTensorResidueRead F L R f).commutes a

theorem geometricTensorResidueRead_right (b : R) :
    geometricTensorResidueRead F L R f ((includeRight : R →ₐ[F] L ⊗[F] R) b) =
      algebraMap F L (f b) := by
  simp only [geometricTensorResidueRead, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

theorem geometricTensorResidueRead_surjective :
    Function.Surjective (geometricTensorResidueRead F L R f) :=
  fun a => ⟨(includeLeft : L →ₐ[L] L ⊗[F] R) a, geometricTensorResidueRead_left F L R f a⟩

variable [IsLocalRing R]

theorem geometricTensorResidueRead_ker
    (hf : RingHom.ker f.toRingHom = IsLocalRing.maximalIdeal R) :
    RingHom.ker (geometricTensorResidueRead F L R f).toRingHom =
      geometricLocalTensorIdeal F L R := by
  let T := L ⊗[F] R
  let J := geometricLocalTensorIdeal F L R
  let g := geometricTensorResidueRead F L R f
  let il : L →ₐ[L] T := includeLeft
  let ir : R →ₐ[F] T := includeRight
  let q : T →ₐ[L] T ⧸ J := Ideal.Quotient.mkₐ L J
  have hleft (a : L) : g (il a) = a := geometricTensorResidueRead_left F L R f a
  have hright (b : R) : g (ir b) = algebraMap F L (f b) := geometricTensorResidueRead_right F L R f b
  have hdiff (b : R) : b - algebraMap F R (f b) ∈ IsLocalRing.maximalIdeal R := by
    rw [← hf, RingHom.mem_ker]
    change f (b - algebraMap F R (f b)) = 0
    rw [map_sub, f.commutes]
    change f b - f b = 0
    exact sub_self _
  have hRightComp (b : R) : q (ir b) = q (il (g (ir b))) := by
    rw [hright]
    have hcoeff : il (algebraMap F L (f b)) = ir (algebraMap F R (f b)) :=
      DFunLike.congr_fun (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
        (R := F) (A := L) (B := R)) (f b)
    rw [hcoeff]
    apply sub_eq_zero.mp
    rw [← map_sub, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem ir.toRingHom (hdiff b))
  have hcmp : q = (q.comp il).comp g := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro a
      change q (il a) = q (il (g (il a)))
      rw [hleft]
    · apply AlgHom.ext
      intro b
      exact hRightComp b
  change RingHom.ker g.toRingHom = J
  apply le_antisymm
  · intro a ha
    change g a = 0 at ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q a = 0
    rw [DFunLike.congr_fun hcmp a]
    change q (il (g a)) = 0
    rw [ha, map_zero, map_zero]
  · change Ideal.map ir.toRingHom (IsLocalRing.maximalIdeal R) ≤ RingHom.ker g.toRingHom
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    change g (ir b) = 0
    have hb' : f b = 0 := by
      rw [← hf] at hb
      exact hb
    rw [hright, hb', map_zero]

theorem geometricLocalTensorIdeal_isMaximal
    (hf : RingHom.ker f.toRingHom = IsLocalRing.maximalIdeal R) :
    (geometricLocalTensorIdeal F L R).IsMaximal := by
  rw [← geometricTensorResidueRead_ker F L R f hf]
  exact RingHom.ker_isMaximal_of_surjective _ (geometricTensorResidueRead_surjective F L R f)

#print axioms geometricTensorResidueRead_ker
#print axioms geometricLocalTensorIdeal_isMaximal
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
