import D5ActualCechOpenRepresentableEval

/-! The literal open restriction of the identity generator determines
every value of a module-presheaf morphism out of the free representable. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X : Scheme.{u}}

theorem nativeActualOpenFreeRepresentableEval_read_one (U : X.Opens)
    (M : PresheafOfModules.{u} X.ringCatSheaf.val)
    (g : nativeActualOpenFreeRepresentable U ⟶ M) (V : X.Opensᵒᵖ) (q : V.unop ⟶ U) :
    g.app V (Finsupp.single q 1) = M.map q.op (nativeActualOpenFreeRepresentableEval U M g) := by
  let P := nativeActualOpenFreeRepresentable U
  have h := nativeActualOpenFreeRepresentableGenerator_restrict U V q
  exact (congrArg (fun v : P.obj V => g.app V v) h).symm.trans
    (PresheafOfModules.naturality_apply g q.op (nativeActualOpenFreeRepresentableGenerator U))

theorem nativeActualOpenFreeRepresentableEval_read (U : X.Opens)
    (M : PresheafOfModules.{u} X.ringCatSheaf.val)
    (g : nativeActualOpenFreeRepresentable U ⟶ M) (V : X.Opensᵒᵖ)
    (q : V.unop ⟶ U) (a : X.ringCatSheaf.val.obj V) :
    let y : M.obj V := M.map q.op (nativeActualOpenFreeRepresentableEval U M g)
    g.app V (Finsupp.single q a) = a • y := by
  let v : (nativeActualOpenFreeRepresentable U).obj V := Finsupp.single q 1
  let y : M.obj V := M.map q.op (nativeActualOpenFreeRepresentableEval U M g)
  change g.app V (Finsupp.single q a) = a • y
  have hv : a • v = Finsupp.single q a := by
    change a • (Finsupp.single q (1 : ↑(X.ringCatSheaf.val.obj V))) = _
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [← hv]
  exact ((g.app V).hom.map_smul a v).trans
    (congrArg (fun w : M.obj V => a • w) (nativeActualOpenFreeRepresentableEval_read_one U M g V q))

#print axioms nativeActualOpenFreeRepresentableEval_read_one
#print axioms nativeActualOpenFreeRepresentableEval_read
end HigherReconstruction.D5ActualAffine
end
