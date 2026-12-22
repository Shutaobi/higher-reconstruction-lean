import HigherReconstruction.HRMarkedCFActualVertexInversions31

/-! The signed ordered parent product comparison follows from the true
graded commutativity of these exterior Laurent factors and the explicit
address inversion count, including all actual transpositions. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {b m : ℕ}
set_option maxHeartbeats 1300000

theorem cfActualVertexProducts_perm31 (P : Palette k I)
    (d : Vertex b m → ℤ) (z : Vertex b m → Exterior k I)
    (hz : ∀ v, z v ∈ piece k I (d v))
    {l₁ l₂ : List (Vertex b m)} (h : l₁.Perm l₂) :
    (l₁.map z).prod =
      koszulSign k (cfActualVertexInv31 d l₁-cfActualVertexInv31 d l₂) • (l₂.map z).prod := by
  induction h with
  | nil => simp [koszulSign]
  | cons v h ih =>
    rw [cfActualVertexInv_consDiff31 d v h,List.map_cons,List.prod_cons,List.map_cons,
      List.prod_cons,ih,mul_smul_comm]
  | swap x y l =>
    by_cases hxy : x=y
    · subst y
      simp [koszulSign]
    · rw [cfActualVertexInv_swapSign31 (k:=k) d x y l hxy]
      simp only [List.map_cons,List.prod_cons,← mul_assoc]
      rw [CF.move_piece P (hz y) (hz x),smul_mul_assoc]
  | trans h₁ h₂ ih₁ ih₂ =>
    rw [ih₁,ih₂,smul_smul,← HigherReconstruction.BarMarked.koszulSign_add]
    congr 1
    exact congrArg (koszulSign k) (by ring)

#print axioms cfActualVertexProducts_perm31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
