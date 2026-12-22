import HigherReconstruction.HR67SameFFiniteStructureCechSheafProductDifferential
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.LinearAlgebra.Pi

/-! Sections on W of the literal sheaf Čech product are the concrete
tuple of sections of its same slots. This compares the actually
chosen product and reads its actual projections. It does not use a
sheaf-resolution assertion or a derived functor. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable (X : Scheme.{u}) [CompactSpace X] (W : X.Opens) (n : ℕ)

abbrev nativeSameFFiniteCechSheafEvalSlot
    (q : Intersection (nativeSameFFiniteAffineSize X) n) :
    ModuleCat.{u} (X.ringCatSheaf.val.obj (op W)) :=
  (nativeSameFFiniteStructureCechSheafFamily X n q).val.obj (op W)

def nativeSameFFiniteCechSheafEvalFan :
    Fan (nativeSameFFiniteCechSheafEvalSlot X W n) :=
  Fan.mk ((nativeSameFFiniteStructureCechSheafCochains X n).val.obj (op W))
    (fun q => (nativeSameFFiniteStructureCechSheafProj X n q).val.app (op W))

def nativeSameFFiniteCechSheafEvalFanLimit :
    IsLimit (nativeSameFFiniteCechSheafEvalFan X W n) := by
  let G : X.Modules ⥤ ModuleCat.{u} (X.ringCatSheaf.val.obj (op W)) :=
    SheafOfModules.evaluation X.ringCatSheaf (op W)
  exact isLimitOfHasProductOfPreservesLimit G (nativeSameFFiniteStructureCechSheafFamily X n)

def nativeSameFFiniteCechSheafTupleFan :
    Fan (nativeSameFFiniteCechSheafEvalSlot X W n) := by
  let Z := nativeSameFFiniteCechSheafEvalSlot X W n
  letI (q : Intersection (nativeSameFFiniteAffineSize X) n) : AddCommGroup (Z q) :=
    (Z q).isAddCommGroup
  letI (q : Intersection (nativeSameFFiniteAffineSize X) n) :
      Module (X.ringCatSheaf.val.obj (op W)) (Z q) := (Z q).isModule
  let P := ModuleCat.of (X.ringCatSheaf.val.obj (op W))
    (∀ q : Intersection (nativeSameFFiniteAffineSize X) n, Z q)
  refine Fan.mk (f := Z) P ?_
  intro q
  let Q := Z q
  letI : AddCommGroup (P : Type u) := P.isAddCommGroup
  letI : AddCommGroup (Q : Type u) := Q.isAddCommGroup
  letI : Module (X.ringCatSheaf.val.obj (op W)) (P : Type u) := P.isModule
  letI : Module (X.ringCatSheaf.val.obj (op W)) (Q : Type u) := Q.isModule
  let p : (P : Type u) →ₗ[X.ringCatSheaf.val.obj (op W)] (Q : Type u) :=
    { toFun := fun x => x q
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (ModuleCat.homEquiv (M := P) (N := Q)).symm p

def nativeSameFFiniteCechSheafTupleFanLimit :
    IsLimit (nativeSameFFiniteCechSheafTupleFan X W n) := by
  let Z := nativeSameFFiniteCechSheafEvalSlot X W n
  let T := nativeSameFFiniteCechSheafTupleFan X W n
  refine mkFanLimit T (fun d => ModuleCat.ofHom
    (LinearMap.pi (fun q => (d.proj q).hom) :
      (d.pt : Type u) →ₗ[X.ringCatSheaf.val.obj (op W)]
        (∀ q : Intersection (nativeSameFFiniteAffineSize X) n, Z q))) ?_ ?_
  · intro d j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  · intro d m h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext j
    exact DFunLike.congr_fun (congrArg (fun f : d.pt ⟶ Z j => f.hom) (h j)) x

def nativeSameFFiniteCechSheafEvalTupleIso :
    (nativeSameFFiniteCechSheafEvalFan X W n).pt ≅ (nativeSameFFiniteCechSheafTupleFan X W n).pt :=
  IsLimit.conePointUniqueUpToIso (nativeSameFFiniteCechSheafEvalFanLimit X W n)
    (nativeSameFFiniteCechSheafTupleFanLimit X W n)

theorem nativeSameFFiniteCechSheafEvalTupleIso_apply
    (x : chartSections W (nativeSameFFiniteStructureCechSheafCochains X n))
    (q : Intersection (nativeSameFFiniteAffineSize X) n) :
    ((nativeSameFFiniteCechSheafEvalTupleIso X W n).hom.hom x) q =
      ((nativeSameFFiniteStructureCechSheafProj X n q).val.app (op W)).hom x := by
  let C := nativeSameFFiniteCechSheafEvalFan X W n
  let T := nativeSameFFiniteCechSheafTupleFan X W n
  have e : (nativeSameFFiniteCechSheafEvalTupleIso X W n).hom ≫ T.proj q = C.proj q :=
    (nativeSameFFiniteCechSheafTupleFanLimit X W n).fac C (Discrete.mk q)
  exact DFunLike.congr_fun
    (congrArg (fun m : C.pt ⟶ nativeSameFFiniteCechSheafEvalSlot X W n q => m.hom) e) x

#print axioms nativeSameFFiniteCechSheafEvalFanLimit
#print axioms nativeSameFFiniteCechSheafTupleFanLimit
#print axioms nativeSameFFiniteCechSheafEvalTupleIso_apply
end HigherReconstruction.D5ActualAffine
end
