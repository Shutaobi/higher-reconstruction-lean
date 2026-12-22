import D5ActualCechOpenRepresentableDesc

/-! The inclusion of two actual opens induces the map of their free
representable module presheaves. On a basis vector it postcomposes the
literal open arrow, with its original section-ring coefficient unchanged. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X : Scheme.{u}} {U V : X.Opens}

def nativeActualOpenFreeRepresentableOpenMap (h : V ⟶ U) :
    nativeActualOpenFreeRepresentable V ⟶ nativeActualOpenFreeRepresentable U :=
  nativeActualOpenFreeRepresentableDesc V (nativeActualOpenFreeRepresentable U)
    (Finsupp.single h 1)

theorem nativeActualOpenFreeRepresentableOpenMap_single (h : V ⟶ U) (W : X.Opensᵒᵖ)
    (q : W.unop ⟶ V) (a : X.ringCatSheaf.val.obj W) :
    (nativeActualOpenFreeRepresentableOpenMap h).app W (Finsupp.single q a) =
      Finsupp.single (q ≫ h) a := by
  let P := nativeActualOpenFreeRepresentable U
  let x : P.obj (op V) := Finsupp.single h 1
  change nativeActualOpenFreeRepresentableDescApp V P x W (Finsupp.single q a) = _
  rw [nativeActualOpenFreeRepresentableDescApp_single V P x W q a]
  let z : P.obj W := P.map q.op x
  change a • z = _
  have hz : z = Finsupp.single (q ≫ h) 1 := by
    change nativeActualOpenFreeRepresentableRestrict U q.op (Finsupp.single h 1) = _
    rw [nativeActualOpenFreeRepresentableRestrict_single]
    change Finsupp.single (q ≫ h) ((X.ringCatSheaf.val.map q.op).hom 1) = _
    rw [map_one]
  rw [hz]
  change a • (Finsupp.single (q ≫ h) (1 : ↑(X.ringCatSheaf.val.obj W))) = _
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

#print axioms nativeActualOpenFreeRepresentableOpenMap_single
end HigherReconstruction.D5ActualAffine
end
