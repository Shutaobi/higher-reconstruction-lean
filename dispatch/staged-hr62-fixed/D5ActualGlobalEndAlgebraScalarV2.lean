import D5ActualGlobalEndSheafScalar
import D5ActualSectionsEndFaceComposition
import Mathlib.CategoryTheory.Preadditive.Basic

/-! The algebra structure on the original global End(T) is the actual
structure scalars acting centrally on this same sheaf. The local
evaluation is an algebra homomorphism under the original B-action. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

theorem nativeActualGlobalEnd_ext (T : X.Modules) (f g : End T)
    (h : ∀ (W : X.Opens) (x : chartSections W T), evalLinear W T f x = evalLinear W T g x) :
    f = g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ConcreteCategory.hom_ext
  intro x
  exact h (unop W) x

def nativeActualGlobalEnd_scalarRingHom (T : X.Modules) :
    (X.presheaf.obj (op (⊤ : X.Opens))) →+* End T where
  toFun := nativeActualGlobalEnd_scalar T
  map_zero' := by
    apply nativeActualGlobalEnd_ext T
    intro W x
    change (nativeActualOpenRingRestriction ⊤ W le_top) 0 • x = 0
    rw [map_zero,zero_smul]
  map_one' := by
    apply nativeActualGlobalEnd_ext T
    intro W x
    change (nativeActualOpenRingRestriction ⊤ W le_top) 1 • x = x
    rw [map_one,one_smul]
  map_add' a b := by
    apply nativeActualGlobalEnd_ext T
    intro W x
    let r := nativeActualOpenRingRestriction ⊤ W le_top
    change r (a+b) • x = (r a) • x + (r b) • x
    rw [map_add,add_smul]
  map_mul' a b := by
    apply nativeActualGlobalEnd_ext T
    intro W x
    let r := nativeActualOpenRingRestriction ⊤ W le_top
    change r (a*b) • x = (r a) • ((r b) • x)
    rw [map_mul,mul_smul]

theorem nativeActualGlobalEnd_scalar_commutes (T : X.Modules)
    (a : X.presheaf.obj (op (⊤ : X.Opens))) (g : End T) :
    nativeActualGlobalEnd_scalarRingHom T a * g = g * nativeActualGlobalEnd_scalarRingHom T a := by
  apply nativeActualGlobalEnd_ext T
  intro W x
  let r := nativeActualOpenRingRestriction ⊤ W le_top
  change r a • evalLinear W T g x = evalLinear W T g (r a • x)
  exact ((evalLinear W T g).map_smul (r a) x).symm

variable {B : Type u} [CommRing B]

def nativeActualGlobalEndBaseAlgebra (a : B →+* chartRing (⊤ : X.Opens)) (T : X.Modules) :
    Algebra B (End T) where
  toSMul := (((nativeActualGlobalEnd_scalarRingHom T).comp a).toModule).toSMul
  algebraMap := (nativeActualGlobalEnd_scalarRingHom T).comp a
  commutes' b f := nativeActualGlobalEnd_scalar_commutes T (a b) f
  smul_def' _ _ := rfl

def nativeActualEndOnOpenBaseAlgebra (a : B →+* chartRing (⊤ : X.Opens))
    (W : X.Opens) (T : X.Modules) : Algebra B (NativeActualEndOnOpen T W) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let q : B →+* R := nativeActualOpenBaseScalar a W
  exact Algebra.compHom (NativeActualEndOnOpen T W) q

def nativeActualGlobalEnd_evalAlg (a : B →+* chartRing (⊤ : X.Opens))
    (W : X.Opens) (T : X.Modules) :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Algebra B (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseAlgebra a W T
    End T →ₐ[B] NativeActualEndOnOpen T W := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Algebra B (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseAlgebra a W T
  exact
    { toFun := evalLinear W T
      map_zero' := rfl
      map_one' := rfl
      map_mul' _ _ := rfl
      map_add' _ _ := rfl
      commutes' b := by
        apply LinearMap.ext
        intro x
        change evalLinear W T (nativeActualGlobalEnd_scalar T (a b)) x =
          nativeActualOpenBaseScalar a W b • x
        exact nativeActualGlobalEnd_scalar_reads T (a b) W x }

#print axioms nativeActualGlobalEnd_ext
#print axioms nativeActualGlobalEnd_scalarRingHom
#print axioms nativeActualGlobalEnd_scalar_commutes
#print axioms nativeActualGlobalEnd_evalAlg
end HigherReconstruction.D5ActualAffine
end
