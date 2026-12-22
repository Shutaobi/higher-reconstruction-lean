import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalBlockRing21
import Mathlib.Algebra.DirectSum.Decomposition

/-! Ordered linear compressions in the original ordinary quotient.
They read the actual local vertex on each side and form an orthogonal
family of projections. This does not assert their ranges exhaust Q. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open scoped Classical

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

private abbrev relCornerVertex21 (i : Slot.{0}) : RelativeNormalBlockAlgebra21 S K :=
  relativeNormalBlockMk21 S K (bareCobOneBlock21 K [relativeRawUnitLetter21 S i])

private theorem relCornerVertex_square21 (i : Slot.{0}) :
    relCornerVertex21 S K i * relCornerVertex21 S K i = relCornerVertex21 S K i := by
  unfold relCornerVertex21
  rw [← map_mul]
  exact relativeNormalBlockMk_rel21 S K (.vertex i)

private theorem relCornerVertex_miss21 (i j : Slot.{0}) (h : i ≠ j) :
    relCornerVertex21 S K i * relCornerVertex21 S K j = 0 := by
  unfold relCornerVertex21
  rw [← map_mul]
  exact (relativeNormalBlockMk_rel21 S K (.orthogonal i j h)).trans (map_zero _)

def relativeNormalOrderedCornerProject21 (i j : Slot.{0}) :
    RelativeNormalBlockAlgebra21 S K →ₗ[K] RelativeNormalBlockAlgebra21 S K where
  toFun x := relCornerVertex21 S K i * x * relCornerVertex21 S K j
  map_add' x y := by simp only [mul_add, add_mul]
  map_smul' c x := by
    change relCornerVertex21 S K i * (c • x) * relCornerVertex21 S K j =
      c • (relCornerVertex21 S K i * x * relCornerVertex21 S K j)
    rw [mul_smul_comm, smul_mul_assoc]

theorem relativeNormalOrderedCornerProject_nested21 (i j r s : Slot.{0})
    (x : RelativeNormalBlockAlgebra21 S K) :
    relativeNormalOrderedCornerProject21 S K i j (relativeNormalOrderedCornerProject21 S K r s x) =
      if i = r ∧ j = s then relativeNormalOrderedCornerProject21 S K r s x else 0 := by
  change relCornerVertex21 S K i * (relCornerVertex21 S K r * x * relCornerVertex21 S K s) *
    relCornerVertex21 S K j = _
  calc
    _ = (relCornerVertex21 S K i * relCornerVertex21 S K r) * x *
        (relCornerVertex21 S K s * relCornerVertex21 S K j) := by simp only [mul_assoc]
    _ = _ := by
      by_cases hi : i = r
      · subst r
        by_cases hj : j = s
        · subst s
          rw [relCornerVertex_square21 S K i, relCornerVertex_square21 S K j, if_pos ⟨rfl,rfl⟩]
          rfl
        · rw [relCornerVertex_miss21 S K s j (fun e : s = j => hj e.symm), mul_zero, if_neg (fun h => hj h.2)]
      · rw [relCornerVertex_miss21 S K i r hi, if_neg (fun h => hi h.1)]
        simp only [zero_mul]

def relativeNormalOrderedCornerRange21 (p : Slot.{0} × Slot.{0}) :
    Submodule K (RelativeNormalBlockAlgebra21 S K) :=
  LinearMap.range (relativeNormalOrderedCornerProject21 S K p.1 p.2)

theorem relativeNormalOrderedCornerProject_hit21 {p : Slot.{0} × Slot.{0}}
    {z : RelativeNormalBlockAlgebra21 S K} (hz : z ∈ relativeNormalOrderedCornerRange21 S K p) :
    relativeNormalOrderedCornerProject21 S K p.1 p.2 z = z := by
  obtain ⟨x,rfl⟩ := LinearMap.mem_range.mp hz
  rw [relativeNormalOrderedCornerProject_nested21, if_pos ⟨rfl,rfl⟩]

theorem relativeNormalOrderedCornerProject_miss21 {p q : Slot.{0} × Slot.{0}}
    {z : RelativeNormalBlockAlgebra21 S K} (hz : z ∈ relativeNormalOrderedCornerRange21 S K q)
    (hn : p ≠ q) : relativeNormalOrderedCornerProject21 S K p.1 p.2 z = 0 := by
  obtain ⟨x,rfl⟩ := LinearMap.mem_range.mp hz
  rw [relativeNormalOrderedCornerProject_nested21, if_neg (fun h => hn (Prod.ext h.1 h.2))]

theorem relativeNormalOrderedCornerRange_independent21 :
    iSupIndep (relativeNormalOrderedCornerRange21 S K) := by
  rw [iSupIndep_def]
  intro p
  apply Submodule.disjoint_def.mpr
  intro z hz hz'
  have hker : (⨆ q : Slot.{0} × Slot.{0}, ⨆ (_ : q ≠ p), relativeNormalOrderedCornerRange21 S K q) ≤
      LinearMap.ker (relativeNormalOrderedCornerProject21 S K p.1 p.2) := by
    apply iSup_le
    intro q
    apply iSup_le
    intro hq x hx
    exact LinearMap.mem_ker.mpr (relativeNormalOrderedCornerProject_miss21 S K hx hq.symm)
  exact (relativeNormalOrderedCornerProject_hit21 S K hz).symm.trans (LinearMap.mem_ker.mp (hker hz'))

#print axioms relativeNormalOrderedCornerProject21
#print axioms relativeNormalOrderedCornerProject_nested21
#print axioms relativeNormalOrderedCornerProject_hit21
#print axioms relativeNormalOrderedCornerProject_miss21
#print axioms relativeNormalOrderedCornerRange_independent21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
