import HigherReconstruction.DiagonalAngularStarAnalytic
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

namespace ProductFace
variable [LinearOrder K] {b₁ n₁ b₂ n₂ : ℕ}
variable (A : Analytic K k) (Gin : Graph b₁ n₁) (Gout : Graph b₂ n₂)

abbrev In := OpenChart K b₁ n₁
abbrev Out := OpenChart K b₂ n₂

/-- Coordinates on one face, recorded in independently ordered inner
and quotient charts. The lower-left block may contain cross terms:
its entries need not be computed for the volume comparison. -/
structure Frame where
  mixed : In (K:=K) (b₁:=b₁) (n₁:=n₁) → Out (K:=K) (b₂:=b₂) (n₂:=n₂) →
    Matrix (Slot b₂ n₂) (Slot b₁ n₁) K
  angle : In (K:=K) (b₁:=b₁) (n₁:=n₁) → Out (K:=K) (b₂:=b₂) (n₂:=n₂) →
    Matrix (Slot b₁ n₁ ⊕ Slot b₂ n₂) (Slot b₁ n₁ ⊕ Slot b₂ n₂) K
  restrict : ∀ x y, angle x y =
    Matrix.fromBlocks (Gin.rows x.val) 0 (mixed x y) (Gout.rows y.val)

theorem determinant (F : Frame (K:=K) Gin Gout) (x : In) (y : Out) :
    (F.angle x y).det = (Gin.rows x.val).det * (Gout.rows y.val).det := by
  rw [F.restrict,Matrix.det_fromBlocks_zero₁₂]

/-- Fubini only for this pair of selected signed determinant densities.
An integral over a different open stratum or over a chamber with
additional cross-order restrictions does not automatically supply this. -/
structure Integrals (F : Frame (K:=K) Gin Gout) where
  integral : (In (K:=K) (b₁:=b₁) (n₁:=n₁) × Out (K:=K) (b₂:=b₂) (n₂:=n₂) → K) → K
  face : K
  sign : K
  restrict : face = sign * integral (fun z => (F.angle z.1 z.2).det)
  fubini : integral (fun z => (Gin.rows z.1.val).det * (Gout.rows z.2.val).det) =
    A.chart b₁ n₁ (fun x => (Gin.rows x.val).det) *
    A.chart b₂ n₂ (fun y => (Gout.rows y.val).det)

omit [CharZero k] in
theorem unscaled {F : Frame (K:=K) Gin Gout} (M : Integrals A Gin Gout F) :
    M.face = M.sign * A.chart b₁ n₁ (fun x => (Gin.rows x.val).det) *
      A.chart b₂ n₂ (fun y => (Gout.rows y.val).det) := by
  rw [M.restrict,show (fun z : In × Out => (F.angle z.1 z.2).det) =
    (fun z => (Gin.rows z.1.val).det * (Gout.rows z.2.val).det) from
      funext fun z => determinant Gin Gout F z.1 z.2,M.fubini,mul_assoc]

omit [CharZero k] in
theorem normalized {F : Frame (K:=K) Gin Gout} (M : Integrals A Gin Gout F) :
    A.scalar (M.face / A.τ ^ Fintype.card (Slot b₁ n₁ ⊕ Slot b₂ n₂)) =
      A.scalar M.sign * (A.volumes b₁ n₁).weight Gin * (A.volumes b₂ n₂).weight Gout := by
  rw [unscaled A Gin Gout M,Fintype.card_sum,pow_add,Measure.weight,Measure.weight]
  change A.scalar (_ / _) = A.scalar _ * A.scalar (_ / _) * A.scalar (_ / _)
  rw [← map_mul,← map_mul]
  congr 1
  simp only [div_eq_mul_inv,mul_inv]
  ac_rfl

/- Type-II cluster: r aerial vertices and s ground vertices collide on
the real boundary. The quotient retains one new ground vertex.
Both factors must have at least one aerial vertex for this interface.
The product dimension is one below the ambient chart. -/
theorem boundary_dimension (b n r s : ℕ) (hr : 1 ≤ r) (hf : r ≤ b)
    (hs : s ≤ n) :
    Fintype.card (Slot (r-1) s ⊕ Slot (b-r) (n-s+1)) + 1 =
      Fintype.card (Slot b n) := by
  rw [Fintype.card_sum,dimension,dimension,dimension]
  omega

omit [CharZero k] in
theorem boundary_weight (b n r s : ℕ) (hr : 1 ≤ r) (hf : r ≤ b) (hs : s ≤ n)
    (G : Graph (r-1) s) (H : Graph (b-r) (n-s+1))
    {F : Frame (K:=K) G H} (M : Integrals A G H F) :
    A.scalar (M.face / A.τ ^ (Fintype.card (Slot b n) - 1)) =
      A.scalar M.sign * (A.volumes (r-1) s).weight G *
        (A.volumes (b-r) (n-s+1)).weight H := by
  have h := boundary_dimension b n r s hr hf hs
  rw [← h,Nat.add_sub_cancel]
  exact normalized A G H M

#print axioms boundary_weight
#print axioms boundary_dimension
#print axioms determinant
#print axioms unscaled
#print axioms normalized
end ProductFace

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

