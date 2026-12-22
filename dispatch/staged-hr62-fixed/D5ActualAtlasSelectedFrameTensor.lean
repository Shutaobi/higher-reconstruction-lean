import D5ActualAtlasSectionsRestriction
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! The frame check is on the same section presheaf of one given
original T. A chart needs its genuine frame and its restriction, not
a separately chosen free module of the same rank. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u v
variable {X : Scheme.{u}} {I : Type v}

abbrev NativeActualFreeFrame (I : Type v) (T : X.Modules) (U : X.Opens) :=
  chartSections U T ≃ₗ[chartRing U] (I → chartRing U)

def nativeActualFreeFrameVector [DecidableEq I] {T : X.Modules} {U : X.Opens}
    (F : NativeActualFreeFrame I T U) (i : I) : chartSections U T :=
  F.symm (Pi.single i (1 : chartRing U))

theorem nativeActualFreeFrame_basisVector [Fintype I] [DecidableEq I]
    {T : X.Modules} {U : X.Opens} (F : NativeActualFreeFrame I T U) (i : I) :
    Basis.ofEquivFun F i = nativeActualFreeFrameVector F i :=
  congrFun (Basis.coe_ofEquivFun F) i

def NativeActualFreeFrameFaceReads [DecidableEq I] {T : X.Modules} {U W : X.Opens}
    (h : W ≤ U) (F : NativeActualFreeFrame I T U) (G : NativeActualFreeFrame I T W) : Prop :=
  ∀ i : I, nativeActualSectionsRestriction U W h T (nativeActualFreeFrameVector F i) =
    nativeActualFreeFrameVector G i

theorem nativeActualFreeFrameFaceReads_comp [DecidableEq I] {T : X.Modules} {U V W : X.Opens}
    (hVU : V ≤ U) (hWV : W ≤ V)
    (F : NativeActualFreeFrame I T U) (G : NativeActualFreeFrame I T V)
    (H : NativeActualFreeFrame I T W)
    (fg : NativeActualFreeFrameFaceReads hVU F G) (gh : NativeActualFreeFrameFaceReads hWV G H) :
    NativeActualFreeFrameFaceReads (hWV.trans hVU) F H := by
  intro i
  calc
    _ = nativeActualSectionsRestriction V W hWV T
        (nativeActualSectionsRestriction U V hVU T (nativeActualFreeFrameVector F i)) :=
      nativeActualSectionsRestriction_comp_apply U V W hVU hWV T (nativeActualFreeFrameVector F i)
    _ = nativeActualSectionsRestriction V W hWV T (nativeActualFreeFrameVector G i) :=
      congrArg (nativeActualSectionsRestriction V W hWV T) (fg i)
    _ = _ := gh i

section Tensor
variable [Fintype I] [DecidableEq I]
variable {T : X.Modules} {U W : X.Opens} (h : W ≤ U)
  (F : NativeActualFreeFrame I T U) (G : NativeActualFreeFrame I T W)

def nativeActualFreeFrameTensor :
    letI : Algebra (chartRing U) (chartRing W) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
    (chartRing W ⊗[chartRing U] chartSections U T) ≃ₗ[chartRing W] chartSections W T := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := X.presheaf.obj (op W)
  letI : Algebra R D := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  exact ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl D D) F).trans
    (TensorProduct.piScalarRight R D D I)).trans G.symm

theorem nativeActualFreeFrameTensor_on_vector (i : I) :
    letI : Algebra (chartRing U) (chartRing W) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
    nativeActualFreeFrameTensor h F G ((1 : chartRing W) ⊗ₜ[chartRing U] nativeActualFreeFrameVector F i) =
      nativeActualFreeFrameVector G i := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := X.presheaf.obj (op W)
  letI : Algebra R D := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  change G.symm (TensorProduct.piScalarRight R D D I
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl D D) F)
      ((1 : D) ⊗ₜ[R] F.symm (Pi.single i (1 : R))))) = G.symm (Pi.single i (1 : D))
  rw [TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, F.apply_symm_apply,
    ← TensorProduct.piScalarRight_symm_single R D D I (1 : D) i,
    LinearEquiv.apply_symm_apply]

theorem nativeActualFreeFrameTensor_reads_original
    (reads : NativeActualFreeFrameFaceReads h F G) (x : chartSections U T) :
    letI : Algebra (chartRing U) (chartRing W) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
    nativeActualFreeFrameTensor h F G ((1 : chartRing W) ⊗ₜ[chartRing U] x) =
      nativeActualSectionsRestriction U W h T x := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := X.presheaf.obj (op W)
  letI : Algebra R D := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : Module R (chartSections W T) := nativeActualSectionModule U W h T
  letI : IsScalarTower R D (chartSections W T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let e := (nativeActualFreeFrameTensor h F G).restrictScalars R
  let t : chartSections U T →ₗ[R] (D ⊗[R] chartSections U T) :=
    TensorProduct.mk R D (chartSections U T) (1 : D)
  let r : chartSections U T →ₗ[R] chartSections W T := nativeActualSectionsRestriction U W h T
  have key : e.toLinearMap.comp t = r := by
    apply (Basis.ofEquivFun F).ext
    intro i
    rw [nativeActualFreeFrame_basisVector F i]
    exact (nativeActualFreeFrameTensor_on_vector h F G i).trans (reads i).symm
  exact LinearMap.congr_fun key x

end Tensor

#print axioms nativeActualFreeFrame_basisVector
#print axioms nativeActualFreeFrameFaceReads_comp
#print axioms nativeActualFreeFrameTensor_on_vector
#print axioms nativeActualFreeFrameTensor_reads_original
end HigherReconstruction.D5ActualAffine
end
