import HigherReconstruction.DiagonalAngularStarChamber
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

/- Phase-one analytic boundary.  Intended specialization K=ℝ, k=ℂ,
   scalar the real inclusion, τ=2π.  chart is the UNNORMALIZED Lebesgue
   integral over the actual chart. No weight table, star integral, graph
   relation or Taylor map is supplied.  Whole-space additivity is requested
   only on the finite sum of restricted integrable Cauchy products. -/
structure Analytic (K : Type z) [Field K] [LinearOrder K] (k : Type) [Field k] where
  positive : (0:K) < 1
  τ : K
  nonzero : τ ≠ 0
  scalar : K →+* k
  chart : ∀ b n, (OpenChart K b n → K) → K
  zero : ∀ b n, chart b n 0 = 0
  negative : ∀ b n f, chart b n (-f) = -chart b n f
  axis : (K → K) → K
  one_axis : axis cauchy = τ
  whole : ∀ n, ((Fin n → K) → K) → K
  fubini : ∀ n, whole n kernel = axis cauchy ^ n
  diagonal_null : ∀ n, whole n distinctKernel = whole n kernel
  sum_integral : ∀ n, whole n (fun x => ∑ σ : Equiv.Perm (Fin n), chamber (x ∘ σ)) =
    ∑ σ : Equiv.Perm (Fin n), whole n (fun x => chamber (x ∘ σ))
  symmetry : ∀ n (σ : Equiv.Perm (Fin n)),
    whole n (fun x => chamber (x ∘ σ)) = whole n chamber
  restriction : ∀ n, whole n chamber = chart 0 n
    (fun x => kernel ((orderedEquiv positive n x).val))

namespace Analytic
variable [LinearOrder K] (A : Analytic K k)

/-- The convention τ⁻ᵈ is fixed at each chart dimension, before the
graph determinant is supplied. It applies to all Taylor arities. -/
def volumes : Volumes K k := fun b m =>
  { integrate := fun f => A.chart b m f / A.τ ^ Fintype.card (Slot b m)
    zero := by rw [A.zero,zero_div]
    scalar := A.scalar }

omit [CharZero k] in
theorem ordered (n : ℕ) :
    (n.factorial:K) * A.chart 0 n (fun x => kernel (project x)) = A.τ ^ n := by
  have h := A.sum_integral n
  rw [show (fun x : Fin n → K => ∑ σ : Equiv.Perm (Fin n), chamber (x ∘ σ))
      = distinctKernel from funext chamber_partition,A.diagonal_null,A.fubini,A.one_axis] at h
  simp only [A.symmetry,Finset.sum_const,Finset.card_univ,Fintype.card_perm,
      Fintype.card_fin,nsmul_eq_mul,A.restriction] at h
  exact h.symm

omit [CharZero k] in
theorem unscaled (n : ℕ) :
    (n.factorial:K) * (A.volumes 0 n).integrate (fun x => kernel (project x)) = 1 := by
  change (n.factorial:K) * (A.chart 0 n (fun x => kernel (project x)) /
    A.τ ^ Fintype.card (Slot 0 n)) = 1
  rw [← mul_div_assoc,A.ordered,Fintype.card_congr (down n),Fintype.card_fin,
    div_self (pow_ne_zero _ A.nonzero)]

omit [CharZero k] in
theorem normalized (n : ℕ) : Normalized (A.volumes 0 n) := by
  have h := congrArg A.scalar (A.unscaled n)
  rw [map_mul,map_natCast,map_one] at h
  exact eq_inv_of_mul_eq_one_right h

omit [CharZero k] in
theorem graph_weight (n : ℕ) :
    (A.volumes 0 n).weight (graph n) = (n.factorial:k)⁻¹ :=
  (weight _).trans (A.normalized n)

theorem first (js : Fin 1 → Weight.Key I) (w : Fin n → E B) :
    B.basic.repr (mixed o js w (A.volumes 0 n) (rows B o js n)) =
      Cut.singleton B o (js 0) (List.ofFn w) :=
  first_read B o js w _ (A.normalized n)

#print axioms ordered
#print axioms unscaled
#print axioms normalized
#print axioms graph_weight
#print axioms first
end Analytic

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

