import D5GeoActualCartanWireUniversalEquation

/-! The two sides are literal inverse coordinate maps. These
identities hold over the original parameter ring, before quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K]

private theorem wireCartanRaw_wireGround (i a : K) :
    wireCartanRaw K i (cartanWireGround K a) = wireCartanGround K a := by
  change wireCartanRaw K i (MvPolynomial.C (MvPolynomial.C a)) = _
  rw [wireCartanRaw_C, wireCartanCoeff_C]

private theorem cartanWireRaw_wireCoeff (i : K) :
    (cartanWireRaw K i).comp (wireCartanCoeff K) =
      (MvPolynomial.C : HROriginalWireBase.Coeff K →+* HROriginalWireBase.Raw K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change cartanWireRaw K i (wireCartanCoeff K (MvPolynomial.C a)) = cartanWireGround K a
    rw [wireCartanCoeff_C, cartanWireRaw_ground]
  · intro j
    cases j with
    | none =>
      change cartanWireRaw K i (wireCartanCoeff K (HROriginalWireBase.z K)) =
        MvPolynomial.C (HROriginalWireBase.z K)
      rw [wireCartanCoeff_z, map_neg, cartanWireRaw_X1, neg_neg]
    | some j =>
      change cartanWireRaw K i (wireCartanCoeff K (HROriginalWireBase.root K j)) =
        MvPolynomial.C (HROriginalWireBase.root K j)
      rw [wireCartanCoeff_root, cartanWireRaw_mark]

theorem wireCartanRaw_cartanWireRaw (i : K) (hi : i^2 = -1) :
    (wireCartanRaw K i).comp (cartanWireRaw K i) = RingHom.id (CartanAmbient K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change wireCartanRaw K i (cartanWireRaw K i (MvPolynomial.C a)) = MvPolynomial.C a
    rw [cartanWireRaw_C]
    exact DFunLike.congr_fun (wireCartanRaw_originalB K i) a
  · intro j
    fin_cases j
    · change wireCartanRaw K i (cartanWireRaw K i (MvPolynomial.X 0)) = MvPolynomial.X 0
      have hc : -(wireCartanGround K i) * wireCartanGround K i = 1 := by
        calc
          _ = -(wireCartanGround K i ^ 2) := by ring
          _ = 1 := by rw [wireCartanGround_sq K i hi, neg_neg]
      rw [cartanWireRaw_X0, map_mul, map_neg, wireCartanRaw_wireGround, wireCartanRaw_X,
        ← mul_assoc, hc, one_mul]
    · change wireCartanRaw K i (cartanWireRaw K i (MvPolynomial.X 1)) = MvPolynomial.X 1
      rw [cartanWireRaw_X1, map_neg, wireCartanRaw_C, wireCartanCoeff_z, neg_neg]
    · change wireCartanRaw K i (cartanWireRaw K i (MvPolynomial.X 2)) = MvPolynomial.X 2
      rw [cartanWireRaw_X2, map_neg, wireCartanRaw_Y, neg_neg]

theorem cartanWireRaw_wireCartanRaw (i : K) (hi : i^2 = -1) :
    (cartanWireRaw K i).comp (wireCartanRaw K i) = RingHom.id (HROriginalWireBase.Raw K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change cartanWireRaw K i (wireCartanRaw K i (MvPolynomial.C a)) = MvPolynomial.C a
    rw [wireCartanRaw_C]
    exact DFunLike.congr_fun (cartanWireRaw_wireCoeff K i) a
  · intro j
    cases j
    · change cartanWireRaw K i (wireCartanRaw K i (HROriginalWireBase.x K)) = HROriginalWireBase.x K
      have hc : cartanWireGround K i * -(cartanWireGround K i) = 1 := by
        calc
          _ = -(cartanWireGround K i ^ 2) := by ring
          _ = 1 := by rw [cartanWireGround_sq K i hi, neg_neg]
      rw [wireCartanRaw_X, map_mul, cartanWireRaw_ground, cartanWireRaw_X0,
        ← mul_assoc, hc, one_mul]
    · change cartanWireRaw K i (wireCartanRaw K i (HROriginalWireBase.y K)) = HROriginalWireBase.y K
      rw [wireCartanRaw_Y, map_neg, cartanWireRaw_X2, neg_neg]

def actualWireCartanRawEquiv (i : K) (hi : i^2 = -1) : HROriginalWireBase.Raw K ≃+* CartanAmbient K where
  toEquiv := {
    toFun := wireCartanRaw K i
    invFun := cartanWireRaw K i
    left_inv := fun a => DFunLike.congr_fun (cartanWireRaw_wireCartanRaw K i hi) a
    right_inv := fun a => DFunLike.congr_fun (wireCartanRaw_cartanWireRaw K i hi) a
  }
  map_mul' := map_mul (wireCartanRaw K i)
  map_add' := map_add (wireCartanRaw K i)

#print axioms wireCartanRaw_cartanWireRaw
#print axioms cartanWireRaw_wireCartanRaw
#print axioms actualWireCartanRawEquiv
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
