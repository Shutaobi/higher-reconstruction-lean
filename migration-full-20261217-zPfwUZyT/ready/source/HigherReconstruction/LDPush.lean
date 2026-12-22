import HigherReconstruction.LDTransfer

/-! Literal images of homogeneous cycles under the given map. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local
open BarTriangular BarCoderivation BarVariation HHBarMap COS
open ContactDescent.Small ContactDescent.Small.SelectedCells HHBarMap.DGSide
open scoped Classical
universe u
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4700
variable {k : Type u} [Field k] {X Y : Live k}

variable (e : Edge X.val Y.val)

def push : Total X →ₗ[k] Total Y := DFinsupp.mapRange.linearMap e.f.cycles

theorem push_single (n : ℤ) (z : Cy X n) :
    push (X:=X) (Y:=Y) e (DFinsupp.single n z) =
      DFinsupp.single n (e.f.cycles n z) := by
  apply DFinsupp.ext
  intro j
  change e.f.cycles j ((DFinsupp.single n z : Total X) j) = _
  by_cases h : j = n
  · subst j
    rw [DFinsupp.single_eq_same,DFinsupp.single_eq_same]
  · rw [DFinsupp.single_eq_of_ne h,DFinsupp.single_eq_of_ne h,map_zero]

theorem push_read (P : Coordinates X) (R : Coordinates Y) :
    (incl R.r).comp (push (X:=X) (Y:=Y) e) =
      (unary (strictEdge e P.r R.r)).comp (incl P.r) := by
  apply DFinsupp.lhom_ext
  intro n z
  rw [LinearMap.comp_apply,LinearMap.comp_apply,push_single,
    incl_single,incl_single,strictEdge_first,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearEquiv.coe_coe,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rfl

theorem push_class :
    (quotient Y).comp (push (X:=X) (Y:=Y) e) =
      (DFinsupp.mapRange.linearEquiv e.equiv).toLinearMap.comp (quotient X) := by
  apply LinearMap.ext
  intro v
  apply DFinsupp.ext
  intro n
  exact (e.f.onH_mk n (v n)).symm

#print axioms push
#print axioms push_single
#print axioms push_read
#print axioms push_class
end HigherReconstruction.HHPrimitive.Anchor.Local
end
