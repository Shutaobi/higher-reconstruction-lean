import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The free representable module presheaf's actual open slots and
restriction on a basis element.  This uses the same scheme structure
ring on each open, and composes the literal open arrow in the index. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X : Scheme.{u}}

abbrev nativeActualOpenFreeRepresentableSlot (U : X.Opens) (V : X.Opensᵒᵖ) :
    ModuleCat.{u} (X.ringCatSheaf.val.obj V) :=
  ModuleCat.of _ ((V.unop ⟶ U) →₀ ↑(X.ringCatSheaf.val.obj V))

abbrev nativeActualOpenFreeRepresentableRestricted (U : X.Opens)
    {V W : X.Opensᵒᵖ} (f : V ⟶ W) : ModuleCat.{u} (X.ringCatSheaf.val.obj V) :=
  (ModuleCat.restrictScalars (X.ringCatSheaf.val.map f).hom).obj
    (nativeActualOpenFreeRepresentableSlot U W)

def nativeActualOpenFreeRepresentableRestrict (U : X.Opens) {V W : X.Opensᵒᵖ} (f : V ⟶ W) :
    nativeActualOpenFreeRepresentableSlot U V ⟶ nativeActualOpenFreeRepresentableRestricted U f :=
  ModuleCat.ofHom (X := nativeActualOpenFreeRepresentableSlot U V)
    (Y := nativeActualOpenFreeRepresentableRestricted U f)
    (Finsupp.linearCombination (X.ringCatSheaf.val.obj V)
      (fun q : V.unop ⟶ U => Finsupp.single (f.unop ≫ q) 1))

theorem nativeActualOpenFreeRepresentableRestrict_single (U : X.Opens)
    {V W : X.Opensᵒᵖ} (f : V ⟶ W) (q : V.unop ⟶ U) (a : X.ringCatSheaf.val.obj V) :
    nativeActualOpenFreeRepresentableRestrict U f (Finsupp.single q a) =
      Finsupp.single (f.unop ≫ q) ((X.ringCatSheaf.val.map f).hom a) := by
  change (Finsupp.linearCombination (M := nativeActualOpenFreeRepresentableRestricted U f)
      (X.ringCatSheaf.val.obj V) (fun b : V.unop ⟶ U => Finsupp.single (f.unop ≫ b) 1))
      (Finsupp.single q a) = _
  rw [Finsupp.linearCombination_single]
  let z : nativeActualOpenFreeRepresentableRestricted U f := Finsupp.single (f.unop ≫ q) 1
  change a • z = _
  calc
    a • z = (X.ringCatSheaf.val.map f).hom a •
        (show nativeActualOpenFreeRepresentableSlot U W from z) :=
      ModuleCat.restrictScalars.smul_def (X.ringCatSheaf.val.map f).hom a z
    _ = _ := by
      change (X.ringCatSheaf.val.map f).hom a •
          (Finsupp.single (f.unop ≫ q) (1 : ↑(X.ringCatSheaf.val.obj W))) = _
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]

#print axioms nativeActualOpenFreeRepresentableRestrict
#print axioms nativeActualOpenFreeRepresentableRestrict_single
end HigherReconstruction.D5ActualAffine
end
