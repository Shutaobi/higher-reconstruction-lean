import HigherReconstruction.DiagonalAngularFaceStarBlock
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

namespace StarCluster.Index
variable {m b s l : ℕ} [LinearOrder K] (C : Index m s l)

/-- CF A.6 type-II sign; the real prefix length is the marked rank in
the ordered quotient. It is geometric, independent of edge order and
graded coefficient signs. -/
def exponent : ℤ := (C.mark.val:ℤ)*s + C.mark.val + s

include C in
theorem face_dim :
    Fintype.card (Slot 0 s ⊕ Slot b (l+1)) + 1 =
      Fintype.card (Slot (b+1) m) := by
  have h := Fintype.card_congr C.split
  rw [Fintype.card_fin,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at h
  rw [Fintype.card_sum,Angle.dimension,Angle.dimension,Angle.dimension]
  omega

variable (A : Analytic K k) (hs : 0 < s) (G : Graph b (l+1))

/- Only the selected product restriction and Fubini on its two literal
weights are named. No aggregate Stokes equation is an input here. -/
structure Integral where
  face : K
  integrate : (OpenChart K 0 s × OpenChart K b (l+1) → K) → K
  restriction : face = koszulSign K C.exponent * integrate (fun z =>
    (C.regular hs G 0 (fun i => z.1.val (.inr i)) z.2.val).det)
  fubini : integrate (fun z => ((graph s).rows z.1.val).det * (G.rows z.2.val).det) =
    A.chart 0 s (fun x => ((graph s).rows x.val).det) *
    A.chart b (l+1) (fun x => (G.rows x.val).det)

omit [Field K] [LinearOrder K] in
theorem chart_eq (x : Chart K 0 s) :
    circleFree (K:=K) (fun i => x (.inr i)) = x := by
  funext a
  rcases a with ⟨j,_⟩|j
  · exact Fin.elim0 j
  · rfl

omit [CharZero k] in
theorem normalized (D : C.Integral A hs G) :
    A.scalar (D.face / A.τ ^ (Fintype.card (Slot (b+1) m) - 1)) =
      A.scalar (koszulSign K C.exponent) * (A.volumes 0 s).weight (graph s) *
        (A.volumes b (l+1)).weight G := by
  have a : (fun z : OpenChart K 0 s × OpenChart K b (l+1) =>
    (C.regular hs G 0 (fun i => z.1.val (.inr i)) z.2.val).det) =
    fun z => ((graph s).rows z.1.val).det * (G.rows z.2.val).det := by
    funext z
    rw [C.exact_det,chart_eq]
  rw [D.restriction,a,D.fubini,← C.face_dim,Nat.add_sub_cancel,Fintype.card_sum,pow_add,
    Measure.weight,Measure.weight]
  change A.scalar (_ / _) = A.scalar _ * A.scalar (_ / _) * A.scalar (_ / _)
  rw [← map_mul,← map_mul]
  congr 1
  simp only [div_eq_mul_inv,mul_inv]
  ac_rfl

#print axioms face_dim
#print axioms chart_eq
#print axioms normalized
end StarCluster.Index

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

