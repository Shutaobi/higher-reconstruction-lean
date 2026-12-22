import HigherReconstruction.HR67SameFFiniteCechStructureSlotTopLinearEquiv
import HigherReconstruction.HR67SameFFiniteStructureCechSheafEvalTupleIso

/-! The actual global sections of each sheaf-valued Čech product,
restricted to the original base R, are R-linearly equivalent to
the exact old tuple of original intersection sections. The forward
map uses the original projections and the newly checked slot maps;
bijectivity uses the actual evaluation product and those same slots. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}
  (f : X ⟶ Spec R) (n : ℕ)

def nativeSameFFiniteCechSheafGlobalModule :
    Module R (chartSections (⊤ : X.Opens) (nativeSameFFiniteStructureCechSheafCochains X n)) :=
  Module.compHom (chartSections (⊤ : X.Opens) (nativeSameFFiniteStructureCechSheafCochains X n))
    (nativeActualContractionGammaHom f)

def nativeSameFFiniteCechSheafGlobalCoordinates :
    letI : Module R (chartSections (⊤ : X.Opens) (nativeSameFFiniteStructureCechSheafCochains X n)) :=
      nativeSameFFiniteCechSheafGlobalModule f n
    letI : ∀ s, Module R (NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
    chartSections (⊤ : X.Opens) (nativeSameFFiniteStructureCechSheafCochains X n) →ₗ[R]
      Slots (NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)) n := by
  letI : Module R (chartSections (⊤ : X.Opens) (nativeSameFFiniteStructureCechSheafCochains X n)) :=
    nativeSameFFiniteCechSheafGlobalModule f n
  letI : ∀ s, Module R (NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  let p (q : Intersection (nativeSameFFiniteAffineSize X) n) :
      chartSections (⊤ : X.Opens) (nativeSameFFiniteStructureCechSheafCochains X n) →ₗ[chartRing (⊤ : X.Opens)]
        NativeSameFFiniteCechStructureSlotTopSections X q.val :=
    ((nativeSameFFiniteStructureCechSheafProj X n q).val.app (op (⊤ : X.Opens))).hom
  let e (q : Intersection (nativeSameFFiniteAffineSize X) n) :=
    nativeSameFFiniteCechStructureSlotTopLinearEquiv f q.val
  refine { toFun := fun x q => e q (p q x), map_add' := ?_, map_smul' := ?_ }
  · intro x y
    funext q
    change e q (p q (x + y)) = e q (p q x) + e q (p q y)
    exact (congrArg (fun z => e q z) ((p q).map_add x y)).trans ((e q).map_add (p q x) (p q y))
  · intro r x
    funext q
    letI : Module R (NativeSameFFiniteCechStructureSlotTopSections X q.val) :=
      nativeSameFFiniteCechStructureSlotTopModule f q.val
    change e q (p q (r • x)) = r • e q (p q x)
    have hp : p q (r • x) = r • p q x := by
      change p q (nativeActualContractionGammaHom f r • x) =
        nativeActualContractionGammaHom f r • p q x
      exact (p q).map_smul _ _
    exact (congrArg (fun z => e q z) hp).trans ((e q).map_smul r (p q x))

theorem nativeSameFFiniteCechSheafGlobalCoordinates_apply
    (x : chartSections (⊤ : X.Opens) (nativeSameFFiniteStructureCechSheafCochains X n))
    (q : Intersection (nativeSameFFiniteAffineSize X) n) :
    nativeSameFFiniteCechSheafGlobalCoordinates f n x q =
      nativeSameFFiniteCechStructureSlotTopLinearEquiv f q.val
        (((nativeSameFFiniteStructureCechSheafProj X n q).val.app (op (⊤ : X.Opens))).hom x) :=
  rfl

def nativeSameFFiniteCechSheafGlobalCoordinatesEquiv :
    letI : Module R (chartSections (⊤ : X.Opens) (nativeSameFFiniteStructureCechSheafCochains X n)) :=
      nativeSameFFiniteCechSheafGlobalModule f n
    letI : ∀ s, Module R (NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
    chartSections (⊤ : X.Opens) (nativeSameFFiniteStructureCechSheafCochains X n) ≃ₗ[R]
      Slots (NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)) n := by
  letI : Module R (chartSections (⊤ : X.Opens) (nativeSameFFiniteStructureCechSheafCochains X n)) :=
    nativeSameFFiniteCechSheafGlobalModule f n
  letI : ∀ s, Module R (NativeSameFSectionSlot (nativeSameFFiniteAffineOpen X) (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f (nativeSameFFiniteAffineOpen X) (nativeStructureModule X)
  let T := nativeSameFFiniteCechSheafEvalTupleIso X (⊤ : X.Opens) n
  let t := T.toLinearEquiv
  let e (q : Intersection (nativeSameFFiniteAffineSize X) n) :=
    nativeSameFFiniteCechStructureSlotTopLinearEquiv f q.val
  refine LinearEquiv.ofBijective (nativeSameFFiniteCechSheafGlobalCoordinates f n) ⟨?_, ?_⟩
  · intro x y h
    apply t.injective
    funext q
    have hx := nativeSameFFiniteCechSheafEvalTupleIso_apply X (⊤ : X.Opens) n x q
    have hy := nativeSameFFiniteCechSheafEvalTupleIso_apply X (⊤ : X.Opens) n y q
    have hq : e q (((nativeSameFFiniteStructureCechSheafProj X n q).val.app (op (⊤ : X.Opens))).hom x) =
        e q (((nativeSameFFiniteStructureCechSheafProj X n q).val.app (op (⊤ : X.Opens))).hom y) :=
      congrFun h q
    exact hx.trans (((e q).injective hq).trans hy.symm)
  · intro y
    let z : (nativeSameFFiniteCechSheafTupleFan X (⊤ : X.Opens) n).pt :=
      fun q => (e q).symm (y q)
    obtain ⟨x, hx⟩ := t.surjective z
    refine ⟨x, ?_⟩
    funext q
    have hp := nativeSameFFiniteCechSheafEvalTupleIso_apply X (⊤ : X.Opens) n x q
    have hq : (T.hom.hom x) q = (e q).symm (y q) := congrFun hx q
    exact (congrArg (fun a => e q a) (hp.symm.trans hq)).trans ((e q).apply_symm_apply (y q))

#print axioms nativeSameFFiniteCechSheafGlobalCoordinates_apply
#print axioms nativeSameFFiniteCechSheafGlobalCoordinatesEquiv
end HigherReconstruction.D5ActualAffine
end
