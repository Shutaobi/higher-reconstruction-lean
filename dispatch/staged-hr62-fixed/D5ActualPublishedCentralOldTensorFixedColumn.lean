import D5ActualPublishedCentralOldTensorFromOriginalPointed

/-! Restrict the same-original ordinary tensor comparison to its
literal fixed columns. This does not identify those columns with
reference covariants or supply a derived comparison. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
variable {R A B : Type u} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

def fixedAlongAlgebraIso (e : A ≃ₐ[R] B) (a b : A) :
    fixed (R := R) a b ≃ₗ[R] fixed (R := R) (e a) (e b) where
  toFun x := ⟨e x.val, (mem_fixed (e a) (e b) _).mpr (by
    simpa only [map_mul] using congrArg (fun z : A => e z) ((mem_fixed a b x.val).mp x.property))⟩
  invFun x := ⟨e.symm x.val, (mem_fixed a b _).mpr (by
    apply e.injective
    simpa only [map_mul, e.apply_symm_apply] using ((mem_fixed (e a) (e b) x.val).mp x.property))⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)
  map_smul' r x := by
    apply Subtype.ext
    change e (r • x.val) = r • e x.val
    simp only [Algebra.smul_def, map_mul, e.commutes]

#print axioms fixedAlongAlgebraIso
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut HROriginalKMIndependentOldRawAtlas
open ChartLift Moment.Transfer.GeometryMap.Reduction
open scoped TensorProduct
universe u
attribute [local instance] centralAlg
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {U : (independentOldRawScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {T' : (publishedCompletedCentralSurface K c i hi).Modules}
variable {ins : End U →+* End (nativeD5PublishedBundleAsNative K c i hi T)}
variable (p : NativeD5IndependentOldPointedForPublished K c i hi ins)
variable (cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T T')

def nativeD5PublishedCentralOldTensorFixedColumn (a b : End U) :
    letI : Algebra (Ambient K) (End U) := nativeD5IndependentOldAmbientEndAlgebraForTime K U i
    letI : Algebra (Local.BaseRing c) (End T) :=
      nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCompletedGammaForTimeCut K c i hi) T
    letI : Algebra (Local.BaseRing c) (End (nativeD5PublishedBundleAsNative K c i hi T)) :=
      nativeD5CompletedNativeEndAlgebra K c i hi T
    letI : Algebra (centralRing K) (End T') :=
      nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) T'
    Time.fixed (R := centralRing K) ((1 : centralRing K) ⊗ₜ[Ambient K] a)
        ((1 : centralRing K) ⊗ₜ[Ambient K] b) ≃ₗ[centralRing K]
      Time.fixed (R := centralRing K)
        (cut.red ((nativeD5PublishedEndAsNativeAlgEquiv K c i hi T).symm (ins a)))
        (cut.red ((nativeD5PublishedEndAsNativeAlgEquiv K c i hi T).symm (ins b))) := by
  letI : Algebra (Ambient K) (End U) := nativeD5IndependentOldAmbientEndAlgebraForTime K U i
  letI : Algebra (Local.BaseRing c) (End T) :=
    nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCompletedGammaForTimeCut K c i hi) T
  letI : Algebra (Local.BaseRing c) (End (nativeD5PublishedBundleAsNative K c i hi T)) :=
    nativeD5CompletedNativeEndAlgebra K c i hi T
  letI : Algebra (centralRing K) (End T') :=
    nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) T'
  rw [← nativeD5PublishedCentralOldTensorEndEquiv_reads K c i hi p cut a,
    ← nativeD5PublishedCentralOldTensorEndEquiv_reads K c i hi p cut b]
  exact Time.fixedAlongAlgebraIso (nativeD5PublishedCentralOldTensorEndEquiv K c i hi p cut) _ _

#print axioms nativeD5PublishedCentralOldTensorFixedColumn
end HigherReconstruction.D5ActualAffine
end
