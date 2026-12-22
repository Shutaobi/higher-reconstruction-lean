import HigherReconstruction.LIFibre
import HigherReconstruction.LDBar

/-! The assembled dg algebra at a selected object has the actual
homogeneous cochain basis labelled by its diagonal in the raw alphabet. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap HHBarMap.DGSide
open HHPrimitive HHPrimitive.COS HHPrimitive.Anchor HHPrimitive.Anchor.Local
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical
universe u v
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 4700
variable {k : Type u} [Field k] {D : Category.{u,u,v} k} {E T : D.Obj}
    (S : ShiftRows D E T)

variable (i : Slot.{u})
local notation "A" => (D.dg.atLabel (S.labels.obj i))
def basis : Module.Basis (Cut S i) k (S.liveEnd i).val.T :=
  Module.Basis.ofRepr (view S i).symm

theorem encode_put (n : ℤ) (x : (Ch S i i).X n) :
    (basis S i).repr (Assemble.put A n x) = narrow S i n x :=
  ((view S i).symm_apply_eq.mpr (narrow_view S i n x).symm)

theorem basis_val (n : ℤ) (a : IX S i i n) :
    basis S i (diag S i n a) = Assemble.put A n (B S i i n a) := by
  apply (basis S i).repr.injective
  rw [Module.Basis.repr_self,encode_put,narrow_atom]

theorem narrow_deg (n : ℤ) (x : (Ch S i i).X n) (a : Cut S i)
    (ha : a ∈ (narrow S i n x).support) : a.val.2.1 = n := by
  have hit : a.val ∈ (encode S i i n x).support :=
    by
      have h : narrow S i n x a ≠ 0 := Finsupp.mem_support_iff.mp ha
      exact Finsupp.mem_support_iff.mpr h
  have e : a.val.2.1 - 1 = n - 1 := (encode_typed S i i n x a.val hit).2
  omega

def chart : Coordinates (S.liveEnd i) where
  I := Cut S i
  b := basis S i
  deg a := a.val.2.1
  u := asUnit S i
  un := by
    change basis S i (diag S i 0 (id_basis S i).choose) = _
    rw [basis_val,(id_basis S i).choose_spec]
    rfl
  degree_unit := rfl
  wt := by
    intro a
    obtain ⟨n,b,rfl⟩ := all_diag S i a
    rw [basis_val]
    exact ⟨_,rfl⟩
  coeff := by
    rintro n x ⟨y,rfl⟩ a h
    rw [encode_put] at h
    exact narrow_deg S i n y a h

theorem chart_put (n : ℤ) (x : (Ch S i i).X n) :
    (chart S i).r.symm (Assemble.put A n x) = narrow S i n x := encode_put S i n x
theorem chart_deg : (chart S i).w = g S ∘ (Subtype.val : Cut S i → Letter S) := rfl
theorem chart_unit : (chart S i).u = asUnit S i := rfl

#print axioms basis
#print axioms encode_put
#print axioms basis_val
#print axioms narrow_deg
#print axioms chart
#print axioms chart_put
#print axioms chart_deg
#print axioms chart_unit
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
