import HigherReconstruction.KBGrade
import HigherReconstruction.KBProduct

/-! The degree i off-diagonal coordinate is a map of degree i−1. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG.Interval
open HHPrimitive.COS HHBarMap.DGSide BarCoderivation Enriched
universe u v
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4300
variable {k : Type u} [Field k] {O : Type v} {C : Cat.{u} O} [Enriched k C]

variable (B : DG k C) (X Y : O)

def piece (i : ℤ) : Submodule k (Total B X Y) :=
  (B.chain.raw.space k X X i).prod
    ((B.chain.raw.space k Y Y i).prod (B.chain.raw.space k X Y (i-1)))

theorem graded : DirectSum.IsInternal (piece B X Y) :=
  product_direct (B.chain.internal X X) (product_direct (B.chain.internal Y Y) (shift_direct (B.chain.internal X Y)))

theorem one_mem : unit B X Y ∈ piece B X Y 0 :=
  ⟨B.chain.raw.one_mem X,B.chain.raw.one_mem Y,(B.chain.raw.W X Y _).zero_mem⟩

variable {X Y B} {i j : ℤ} {x y : Total B X Y}

theorem left_weight (h : x ∈ piece B X Y i) : x.1 ∈ B.chain.raw.W X X i := h.1

theorem right_weight (h : x ∈ piece B X Y i) : x.2.1 ∈ B.chain.raw.W Y Y i := h.2.1

theorem middle_weight (h : x ∈ piece B X Y i) : x.2.2 ∈ B.chain.raw.W X Y (i-1) := h.2.2

theorem times_mem (h : x ∈ piece B X Y i) (g : y ∈ piece B X Y j) :
    times B X Y x y ∈ piece B X Y (i+j) := by
  refine ⟨B.chain.raw.mul_mem' (left_weight g) (left_weight h) (add_comm _ _),
    B.chain.raw.mul_mem' (right_weight g) (right_weight h) (add_comm _ _),?_⟩
  change B.chain.raw.mul y.1 x.2.2 + B.chain.raw.mul y.2.2 (sign B Y Y x.2.1) ∈ B.chain.raw.W X Y (i+j-1)
  rw [at_sign B (right_weight h)]
  exact (B.chain.raw.W X Y _).add_mem
    (B.chain.raw.mul_mem' (left_weight g) (middle_weight h) (by omega))
    (B.chain.raw.mul_mem' (middle_weight g) (Enriched.weight _ (right_weight h)) (by omega))

#print axioms graded
#print axioms times_mem

end HigherReconstruction.Periodic.Cat.DG.Interval
