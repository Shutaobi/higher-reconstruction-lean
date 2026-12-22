import HigherReconstruction.KZCorner
import HigherReconstruction.HHBCAnchorPath
/-! The original live end, including its specified unit and ordinary
integer cohomological indexing, in the marked-anchor frame language. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows
open ContactDescent.Small ContactDescent.Small.SelectedCells BarTriangular BarVariation BarCoderivation HHBarMap
open HHPrimitive HHPrimitive.COS
open scoped Classical
universe u v
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5250
variable {k : Type u} [Field k] {D : Category.{u,u,v} k} {E T : D.Obj}
    (S : ShiftRows D E T) (i : Slot.{u})

open HHPrimitive.Anchor
open HigherReconstruction.Periodic (cls unitCy)

def liveEnd : Live k :=
  ⟨Assemble.dg (D.dg.atLabel (S.labels.obj i)),
    Assemble.read_live (L:=D.dg) (y:=S.labels.obj i) (.nil _)
      (S.alive i.1 i.2.down)⟩

def endMark : Letters k (S.Cut i) ≃ₗ[k] (Π₀ n, COS.H (S.liveEnd i).val n) :=
  (S.readEnd i).trans
    (DFinsupp.mapRange.linearEquiv (fun n => Assemble.grade (D.dg.atLabel (S.labels.obj i)) n))

def endFrame (m : Ops k S.labels.Label) : Frame (S.liveEnd i) where
  I := S.Cut i
  unit := S.unitCut i
  wt := S.labels.degree ∘ Subtype.val
  d := insertionBar (S.labels.degree ∘ Subtype.val) (atObject S.matrixIncidence i m)
  mark := S.endMark i

theorem endMark_at (x : Letters k (S.Cut i)) (n : ℤ) :
    S.endMark i x n = Assemble.grade (D.dg.atLabel (S.labels.obj i)) n (S.readEnd i x n) := rfl

theorem endMark_unit :
    S.endMark i (Finsupp.single (S.unitCut i) 1) =
      DFinsupp.single 0 (cls (S.liveEnd i).val 0 (unitCy (S.liveEnd i).val)) := by
  apply DFinsupp.ext
  intro n
  rw [S.endMark_at,S.read_unit]
  by_cases h : n = 0
  · subst n
    rw [DFinsupp.single_eq_same,DFinsupp.single_eq_same]
    exact Assemble.grade_ident _ _
  · rw [DFinsupp.single_eq_of_ne h,DFinsupp.single_eq_of_ne h,map_zero]

theorem endMark_grade (v : Letters k (S.Cut i)) (n : ℤ)
    (h : ∀ a ∈ v.support, S.labels.degree a.val = n-1) :
    S.endMark i v = DFinsupp.single n (S.endMark i v n) := by
  apply DFinsupp.ext
  intro r
  by_cases e : r = n
  · subst r
    rw [DFinsupp.single_eq_same]
  · rw [DFinsupp.single_eq_of_ne e,S.endMark_at]
    have zero : S.readEnd i v r = 0 := by
      apply (S.basis i i r).repr.injective
      apply Finsupp.ext
      intro b
      rw [map_zero,Finsupp.zero_apply,S.read_coeff]
      apply Finsupp.notMem_support_iff.mp
      intro p
      have t : r - 1 = n - 1 := h (S.diagonal i r b) p
      omega
    rw [zero,map_zero]

theorem endMark_coeff (x : Letters k (S.Cut i)) (n : ℤ) (a : S.rankIdx i i n) :
    (S.basis i i n).repr ((Assemble.grade (D.dg.atLabel (S.labels.obj i)) n).symm
      ((S.endMark i x) n)) a = x (S.diagonal i n a) := by
  rw [S.endMark_at,LinearEquiv.symm_apply_apply,S.read_coeff]

#print axioms liveEnd
#print axioms endMark
#print axioms endFrame
#print axioms endMark_at
#print axioms endMark_unit
#print axioms endMark_grade
#print axioms endMark_coeff
end HigherReconstruction.PointRecovery.Morita.ShiftRows
end
