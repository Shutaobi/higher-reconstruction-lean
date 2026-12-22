import D5GeoKMOverlap

/-! The residual product on the exact D₅ first-factor overlap, and its two
rank-one multiplication transitions. This does not identify which is the
chosen perverse tilting summand or construct the scheme atlas. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
open scoped BigOperators
universe u

section Product
variable {R : Type u} [CommRing R]

def residualProduct (d : Side R) (b : Fin 5 → R) : Overlap d :=
  ∏ j : Fin 5, (gen d + coeff d (b j))

def otherProductInSource (d : Side R) (b : Fin 5 → R) : Overlap d :=
  ∏ j : Fin 5, (1 + coeff d (b j) * recipGen d)

def otherProductOnChart (d : Side R) (b : Fin 5 → R) : Overlap d :=
  ∏ j : Fin 5, (1 + coeff d (b j) * gen d)

private theorem residual_product_eq (d : Side R) (b : Fin 5 → R) :
    residualProduct d b = gen d ^ 5 * otherProductInSource d b := by
  unfold residualProduct otherProductInSource
  calc
    (∏ j : Fin 5, (gen d + coeff d (b j))) =
        ∏ j : Fin 5, gen d * (1 + coeff d (b j) * recipGen d) := by
      apply Finset.prod_congr rfl
      intro j _
      rw [mul_add, mul_one, mul_left_comm (gen d) (coeff d (b j)) (recipGen d),
        gen_recip, mul_one]
    _ = gen d ^ 5 * (∏ j : Fin 5, (1 + coeff d (b j) * recipGen d)) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem residual_products_associated (d : Side R) (b : Fin 5 → R) :
    Associated (otherProductInSource d b) (residualProduct d b) := by
  have h : IsUnit (gen d) := isUnit_of_mul_eq_one _ _ (gen_recip d)
  obtain ⟨a, ha⟩ := h.pow 5
  refine ⟨a, ?_⟩
  calc
    otherProductInSource d b * (a : Overlap d) =
        otherProductInSource d b * gen d ^ 5 :=
      congrArg (fun z => otherProductInSource d b * z) ha
    _ = gen d ^ 5 * otherProductInSource d b := mul_comm _ _
    _ = residualProduct d b := (residual_product_eq d b).symm

end Product

private def frameMul {A : Type u} [CommRing A] (a b : A) (h : a * b = 1) :
    A ≃ₗ[A] A where
  toFun x := a * x
  invFun x := b * x
  left_inv x := by
    change b * (a * x) = x
    rw [← mul_assoc, mul_comm b a, h, one_mul]
  right_inv x := by
    change a * (b * x) = x
    rw [← mul_assoc, h, one_mul]
  map_add' x y := mul_add a x y
  map_smul' r x := by
    change a * (r * x) = r * (a * x)
    exact mul_left_comm a r x

section ActualFrames
variable {K : Type u} [Field K]

def frameArcCoeff (c : K) (j : Fin 5) : Local.BaseRing c :=
  Ideal.Quotient.mk (Local.equation c) (Weyl.surfaceArc c j)

theorem actual_residual_product (c : K) (i : {z : K // z^2 = -1}) :
    residualProduct (actual c i) (frameArcCoeff c) =
      gen (actual c i) ^ 5 * otherProductInSource (actual c i) (frameArcCoeff c) :=
  residual_product_eq (actual c i) (frameArcCoeff c)

theorem actual_other_product_reciprocal (c : K) (i : {z : K // z^2 = -1}) :
    actualOverlap c i (otherProductInSource (actual c i) (frameArcCoeff c)) =
      otherProductOnChart (actual c i).rev (frameArcCoeff c) := by
  let f : Overlap (actual c i) →+* Overlap (actual c i).rev :=
    overlapToOther (actual c i)
  unfold otherProductInSource otherProductOnChart
  change f (∏ j : Fin 5, (1 + coeff (actual c i) (frameArcCoeff c j) * recipGen (actual c i))) = _
  calc
    _ = ∏ j : Fin 5, f (1 + coeff (actual c i) (frameArcCoeff c j) * recipGen (actual c i)) :=
      map_prod f.toMonoidHom
        (fun j : Fin 5 => 1 + coeff (actual c i) (frameArcCoeff c j) * recipGen (actual c i))
        Finset.univ
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j _
      rw [f.map_add, f.map_one, f.map_mul]
      change 1 + overlapToOther (actual c i) (coeff (actual c i) (frameArcCoeff c j)) *
        overlapToOther (actual c i) (recipGen (actual c i)) = _
      rw [overlapToOther_coeff, overlapToOther_recip]

theorem actual_residual_same_localization (c : K) (i : {z : K // z^2 = -1}) :
    IsLocalization.Away (otherProductInSource (actual c i) (frameArcCoeff c))
      (Localization.Away (residualProduct (actual c i) (frameArcCoeff c))) :=
  IsLocalization.Away.of_associated
    (residual_products_associated (actual c i) (frameArcCoeff c)).symm

def actualFrameFromU (c : K) (i : {z : K // z^2 = -1}) :
    Overlap (actual c i) ≃ₗ[Overlap (actual c i)] Overlap (actual c i) :=
  frameMul (gen (actual c i)) (recipGen (actual c i)) (gen_recip (actual c i))

def actualFrameOnOther (c : K) (i : {z : K // z^2 = -1}) :
    Overlap (actual c i).rev ≃ₗ[Overlap (actual c i).rev] Overlap (actual c i).rev :=
  frameMul (recipGen (actual c i).rev) (gen (actual c i).rev) (recip_gen (actual c i).rev)

theorem actual_frame_reciprocal (c : K) (i : {z : K // z^2 = -1}) (x : Overlap (actual c i)) :
    actualOverlap c i (actualFrameFromU c i x) =
      actualFrameOnOther c i (actualOverlap c i x) := by
  change actualOverlap c i (gen (actual c i) * x) =
    recipGen (actual c i).rev * actualOverlap c i x
  rw [map_mul, actualOverlap_gen]

theorem actual_dual_frame_reciprocal (c : K) (i : {z : K // z^2 = -1})
    (x : Overlap (actual c i)) :
    actualOverlap c i ((actualFrameFromU c i).symm x) =
      (actualFrameOnOther c i).symm (actualOverlap c i x) := by
  have h : actualOverlap c i (recipGen (actual c i)) = gen (actual c i).rev :=
    overlapToOther_recip (actual c i)
  change actualOverlap c i (recipGen (actual c i) * x) =
    gen (actual c i).rev * actualOverlap c i x
  rw [map_mul, h]

theorem actual_frame_scalar_reciprocal (c : K) (i : {z : K // z^2 = -1})
    (r : Local.BaseRing c) (x : Overlap (actual c i)) :
    actualOverlap c i (actualFrameFromU c i (coeff (actual c i) r * x)) =
      coeff (actual c i).rev r * actualFrameOnOther c i (actualOverlap c i x) := by
  change actualOverlap c i (gen (actual c i) * (coeff (actual c i) r * x)) =
    coeff (actual c i).rev r * (recipGen (actual c i).rev * actualOverlap c i x)
  simp only [map_mul, actualOverlap_gen, actualOverlap_coeff]
  exact mul_left_comm _ _ _

end ActualFrames

#print axioms actual_residual_product
#print axioms actual_other_product_reciprocal
#print axioms actual_residual_same_localization
#print axioms actual_frame_reciprocal
#print axioms actual_dual_frame_reciprocal
#print axioms actual_frame_scalar_reciprocal

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap
end
