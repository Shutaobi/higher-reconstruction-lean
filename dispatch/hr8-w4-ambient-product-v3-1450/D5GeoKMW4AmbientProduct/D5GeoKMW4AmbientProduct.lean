import D5GeoKMW4ActualDenseFactorization

/-!
The ambient, not graph, coordinate chart beneath the W4 projective open.
The flattened quotient B4 is the polynomial ring over the very old v=1
scheme in the four independent ratios ξ₁,ξ₂,ξ₃,η₄. No ratio equation or
Pᵥ localization is used. This is the ring side of the genuine ambient
product standard open, before any closed graph cut or completion.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
universe u
variable (K : Type u) [Field K]

inductive W4ProjectiveRatio
  | xi1 | xi2 | xi3 | eta4
  deriving DecidableEq

abbrev W4ProductPoly := MvPolynomial W4ProjectiveRatio (OldVChart K)

private def ratioOldName : W4ProjectiveRatio → OldVar
  | .xi1 => .xi1
  | .xi2 => .xi2
  | .xi3 => .xi3
  | .eta4 => .eta4

private def toProductCoeff : Cartan K →+* W4ProductPoly K :=
  MvPolynomial.C.comp (oldVCoeff K)

private def toProductVar : OldVar → W4ProductPoly K
  | .xPrime => MvPolynomial.C (oldVX K)
  | .yPrime => MvPolynomial.C (oldVY K)
  | .xi1 => MvPolynomial.X .xi1
  | .xi2 => MvPolynomial.X .xi2
  | .xi3 => MvPolynomial.X .xi3
  | .eta4 => MvPolynomial.X .eta4

private def toProductRaw : BPoly K →+* W4ProductPoly K :=
  MvPolynomial.eval₂Hom (toProductCoeff K) (toProductVar K)

private theorem toProductRaw_C (a : Cartan K) :
    toProductRaw K (MvPolynomial.C a) = MvPolynomial.C (oldVCoeff K a) := by
  simp only [toProductRaw, MvPolynomial.eval₂Hom_C, toProductCoeff, RingHom.comp_apply]
private theorem toProductRaw_X (j : OldVar) :
    toProductRaw K (MvPolynomial.X j) = toProductVar K j := by
  simp only [toProductRaw, MvPolynomial.eval₂Hom_X']

private theorem toProductRaw_rel : toProductRaw K (ambientRel K) = 0 := by
  rw [ambientRel, (toProductRaw K).map_add, (toProductRaw K).map_mul,
    toProductRaw_X, toProductRaw_X, toProductRaw_C]
  change MvPolynomial.C (oldVX K) * MvPolynomial.C (oldVY K) +
    MvPolynomial.C (oldVCoeff K (2 * vProduct K)) = 0
  rw [← map_mul, ← map_add]
  change MvPolynomial.C (oldVMk K (MvPolynomial.X false) *
    oldVMk K (MvPolynomial.X true) + oldVMk K (MvPolynomial.C (2 * vProduct K))) = 0
  rw [← map_mul, ← map_add]
  have h : oldVMk K ((MvPolynomial.X false : OldVPoly K) * MvPolynomial.X true +
      MvPolynomial.C (2 * vProduct K)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [h, map_zero]

def w4B4ToProduct : B4 K →+* W4ProductPoly K :=
  Ideal.Quotient.lift (ambientIdeal K) (toProductRaw K) (fun z hz => by
    have h : ambientIdeal K ≤ RingHom.ker (toProductRaw K) := by
      apply Ideal.span_le.mpr
      intro w hw
      have e : w = ambientRel K := Set.mem_singleton_iff.mp hw
      subst w
      exact RingHom.mem_ker.mpr (toProductRaw_rel K)
    exact RingHom.mem_ker.mp (h hz))

private theorem w4B4ToProduct_C (a : Cartan K) :
    w4B4ToProduct K (bCoeff K a) = MvPolynomial.C (oldVCoeff K a) := by
  simpa only [w4B4ToProduct, bCoeff, bMk, RingHom.comp_apply, Ideal.Quotient.lift_mk]
    using toProductRaw_C K a
private theorem w4B4ToProduct_X (j : OldVar) :
    w4B4ToProduct K (bVar K j) = toProductVar K j := by
  simpa only [w4B4ToProduct, bVar, bMk, Ideal.Quotient.lift_mk] using toProductRaw_X K j

private def toB4OldVar : Bool → B4 K
  | false => bVar K OldVar.xPrime
  | true => bVar K OldVar.yPrime
private def toB4OldRaw : OldVPoly K →+* B4 K :=
  MvPolynomial.eval₂Hom (bCoeff K) (toB4OldVar K)

private theorem toB4OldRaw_C (a : Cartan K) :
    toB4OldRaw K (MvPolynomial.C a) = bCoeff K a := by
  simp only [toB4OldRaw, MvPolynomial.eval₂Hom_C]
private theorem toB4OldRaw_X (j : Bool) :
    toB4OldRaw K (MvPolynomial.X j) = toB4OldVar K j := by
  simp only [toB4OldRaw, MvPolynomial.eval₂Hom_X']

private theorem toB4OldRaw_kills : oldVChartIdeal K ≤ RingHom.ker (toB4OldRaw K) := by
  apply Ideal.span_le.mpr
  intro z hz
  have e : z = MvPolynomial.X false * MvPolynomial.X true +
      MvPolynomial.C (2 * vProduct K) := Set.mem_singleton_iff.mp hz
  subst z
  apply RingHom.mem_ker.mpr
  rw [(toB4OldRaw K).map_add, (toB4OldRaw K).map_mul, toB4OldRaw_X, toB4OldRaw_X, toB4OldRaw_C]
  change bMk K (MvPolynomial.X OldVar.xPrime) * bMk K (MvPolynomial.X OldVar.yPrime) +
    bMk K (MvPolynomial.C (2 * vProduct K)) = 0
  rw [← map_mul, ← map_add]
  change bMk K (ambientRel K) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

def w4ProductOldBase : OldVChart K →+* B4 K :=
  Ideal.Quotient.lift (oldVChartIdeal K) (toB4OldRaw K)
    (fun _ h => RingHom.mem_ker.mp (toB4OldRaw_kills K h))

private theorem w4ProductOldBase_C (a : Cartan K) :
    w4ProductOldBase K (oldVCoeff K a) = bCoeff K a := by
  simpa only [w4ProductOldBase, oldVCoeff, oldVMk, RingHom.comp_apply, Ideal.Quotient.lift_mk]
    using toB4OldRaw_C K a
private theorem w4ProductOldBase_XX :
    w4ProductOldBase K (oldVX K) = bVar K OldVar.xPrime := by
  simpa only [w4ProductOldBase, oldVX, oldVMk, Ideal.Quotient.lift_mk, toB4OldVar]
    using toB4OldRaw_X K false
private theorem w4ProductOldBase_YY :
    w4ProductOldBase K (oldVY K) = bVar K OldVar.yPrime := by
  simpa only [w4ProductOldBase, oldVY, oldVMk, Ideal.Quotient.lift_mk, toB4OldVar]
    using toB4OldRaw_X K true

def w4ProductToB4 : W4ProductPoly K →+* B4 K :=
  MvPolynomial.eval₂Hom (w4ProductOldBase K) (fun j => bVar K (ratioOldName j))

private theorem w4ProductToB4_C (a : OldVChart K) :
    w4ProductToB4 K (MvPolynomial.C a) = w4ProductOldBase K a := by
  simp only [w4ProductToB4, MvPolynomial.eval₂Hom_C]
private theorem w4ProductToB4_X (j : W4ProjectiveRatio) :
    w4ProductToB4 K (MvPolynomial.X j) = bVar K (ratioOldName j) := by
  simp only [w4ProductToB4, MvPolynomial.eval₂Hom_X']

theorem w4AmbientProduct_same_old_base :
    (w4B4ToProduct K).comp (w4ProductOldBase K) =
      (MvPolynomial.C : OldVChart K →+* W4ProductPoly K) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change w4B4ToProduct K (w4ProductOldBase K (oldVCoeff K a)) =
      MvPolynomial.C (oldVCoeff K a)
    exact (congrArg (w4B4ToProduct K) (w4ProductOldBase_C K a)).trans
      (w4B4ToProduct_C K a)
  · intro j
    cases j
    · change w4B4ToProduct K (w4ProductOldBase K (oldVX K)) =
        MvPolynomial.C (oldVX K)
      exact (congrArg (w4B4ToProduct K) (w4ProductOldBase_XX K)).trans
        (w4B4ToProduct_X K OldVar.xPrime)
    · change w4B4ToProduct K (w4ProductOldBase K (oldVY K)) =
        MvPolynomial.C (oldVY K)
      exact (congrArg (w4B4ToProduct K) (w4ProductOldBase_YY K)).trans
        (w4B4ToProduct_X K OldVar.yPrime)

private theorem w4AmbientProduct_toBack :
    (w4B4ToProduct K).comp (w4ProductToB4 K) = RingHom.id (W4ProductPoly K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change w4B4ToProduct K (w4ProductToB4 K (MvPolynomial.C a)) = MvPolynomial.C a
    rw [w4ProductToB4_C]
    exact congrArg (fun f : OldVChart K →+* W4ProductPoly K => f a)
      (w4AmbientProduct_same_old_base K)
  · intro j
    change w4B4ToProduct K (w4ProductToB4 K (MvPolynomial.X j)) = _
    rw [w4ProductToB4_X, w4B4ToProduct_X]
    cases j <;> rfl

private theorem w4AmbientProduct_backTo :
    (w4ProductToB4 K).comp (w4B4ToProduct K) = RingHom.id (B4 K) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change w4ProductToB4 K (w4B4ToProduct K (bCoeff K a)) = bCoeff K a
    rw [w4B4ToProduct_C, w4ProductToB4_C, w4ProductOldBase_C]
  · intro j
    change w4ProductToB4 K (w4B4ToProduct K (bVar K j)) = bVar K j
    rw [w4B4ToProduct_X]
    cases j <;> simp only [toProductVar, w4ProductToB4_C, w4ProductToB4_X,
      w4ProductOldBase_XX, w4ProductOldBase_YY, ratioOldName]

/-- Same old base, with exactly the independent W4 ratios. -/
def w4AmbientProductEquiv : B4 K ≃+* W4ProductPoly K :=
  RingEquiv.ofRingHom (w4B4ToProduct K) (w4ProductToB4 K)
    (w4AmbientProduct_toBack K) (w4AmbientProduct_backTo K)

theorem w4AmbientProduct_readOldBase (a : OldVChart K) :
    w4AmbientProductEquiv K (w4ProductOldBase K a) = MvPolynomial.C a :=
  congrArg (fun f : OldVChart K →+* W4ProductPoly K => f a) (w4AmbientProduct_same_old_base K)

theorem w4AmbientProduct_readOriginalRatios (j : W4ProjectiveRatio) :
    w4AmbientProductEquiv K (bVar K (ratioOldName j)) = MvPolynomial.X j := by
  change w4B4ToProduct K (bVar K (ratioOldName j)) = MvPolynomial.X j
  rw [w4B4ToProduct_X]
  cases j <;> rfl

#print axioms w4AmbientProductEquiv
#print axioms w4AmbientProduct_readOldBase
#print axioms w4AmbientProduct_readOriginalRatios

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
end
