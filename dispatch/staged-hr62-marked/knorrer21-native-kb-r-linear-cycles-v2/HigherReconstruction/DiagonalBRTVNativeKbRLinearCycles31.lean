import HigherReconstruction.DiagonalBRTVBoundedHomUnit
import HigherReconstruction.DiagonalBRTVNativeHomotopyIffDelta31
import Mathlib.Algebra.Module.Submodule.Range

/-! The original bounded homogeneous Hom is already R-linear. Extract
its literal closed degree-zero submodule and its degree-minus-one
boundaries; compare the resulting difference relation with the same
chainToKb equality. No competing category and no additivity premise
on K^b are used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
universe u
variable {R : Type u} [CommRing R]

def actualNativeKbRCycles31 (A B : BoundedCoh R) : Submodule R (Homogeneous A B 0) :=
  LinearMap.ker (differential (A:=A) (B:=B) (0:ℤ))

def actualNativeKbRChainCycleEquiv31 (A B : BoundedCoh R) :
    (A ⟶ B) ≃ ↥(actualNativeKbRCycles31 A B) :=
  (nativeCycles A B).trans {
    toFun z := ⟨z.val, LinearMap.mem_ker.mpr z.property⟩
    invFun z := ⟨z.val, LinearMap.mem_ker.mp z.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }

theorem actualNativeKbRChainCycle_val31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (actualNativeKbRChainCycleEquiv31 A B f).val = f.app := rfl

def actualNativeKbRBoundaryLinear31 (A B : BoundedCoh R) :
    Homogeneous A B (-1) →ₗ[R] ↥(actualNativeKbRCycles31 A B) where
  toFun a := ⟨differential (A:=A) (B:=B) (-1 : ℤ) a,
    LinearMap.mem_ker.mpr (delta_square (-1 : ℤ) a)⟩
  map_add' a b := Subtype.ext (delta_add (-1 : ℤ) a b)
  map_smul' c a := Subtype.ext
    (map_smul (differential (A:=A) (B:=B) (-1 : ℤ)) c a)

def actualNativeKbRBoundaries31 (A B : BoundedCoh R) :
    Submodule R ↥(actualNativeKbRCycles31 A B) :=
  LinearMap.range (actualNativeKbRBoundaryLinear31 A B)

theorem actualNativeKbRChainHomotopy_iff31 {A B : BoundedCoh R} (f g : A ⟶ B) :
    homotopyRel R f g ↔
      actualNativeKbRChainCycleEquiv31 A B f - actualNativeKbRChainCycleEquiv31 A B g ∈
        actualNativeKbRBoundaries31 A B := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (NativeMinus.nativeHomotopy_iff_delta31 f g).mp h
    exact ⟨a, Subtype.ext ha⟩
  · intro h
    have h' : ∃ a : Homogeneous A B (-1),
        actualNativeKbRBoundaryLinear31 A B a =
          actualNativeKbRChainCycleEquiv31 A B f - actualNativeKbRChainCycleEquiv31 A B g := h
    obtain ⟨a,ha⟩ := h'
    exact (NativeMinus.nativeHomotopy_iff_delta31 f g).mpr ⟨a,
      congrArg (fun z : ↥(actualNativeKbRCycles31 A B) => z.val) ha⟩

theorem actualNativeKbRChainQuotEquals31 {A B : BoundedCoh R} (f g : A ⟶ B) :
    (chainToKb R).map f = (chainToKb R).map g ↔
      actualNativeKbRChainCycleEquiv31 A B f - actualNativeKbRChainCycleEquiv31 A B g ∈
        actualNativeKbRBoundaries31 A B :=
  (chainToKb_map_eq_iff f g).trans (actualNativeKbRChainHomotopy_iff31 f g)

#print axioms actualNativeKbRCycles31
#print axioms actualNativeKbRChainCycleEquiv31
#print axioms actualNativeKbRChainCycle_val31
#print axioms actualNativeKbRBoundaryLinear31
#print axioms actualNativeKbRBoundaries31
#print axioms actualNativeKbRChainHomotopy_iff31
#print axioms actualNativeKbRChainQuotEquals31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end
