import HigherReconstruction.HHAngularCFDirected

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration

namespace OrderingSign
variable (G : Graph b m) (c : Colour b m I) (d : Vertex b m → ℤ)
    (e f : Slot b m) (v : Vertex b m)

/- Expansion of the literal signs in A.8: the current coefficient
degree is the initial one less all coordinates already hit; the current
tangent degree has lost exactly the dual letters already used. -/

def allDual : ℤ := ∑ t, if Sum.inl (G.src t) = v then dual c t else 0

def originalPrefix : ℤ := ∑ u, if address u < address v then d u + allDual G c u else 0

def debit : ℤ :=
  (if address (G.dst f) < address v then axisDegree (c f) else 0) +
  (if address (.inl (G.src f) : Vertex b m) < address v then dual c f else 0)

theorem remains_exact :
    remains G c e v = allDual G c v -
      ∑ t, if position e < position t ∧ Sum.inl (G.src t) = v then dual c t else 0 := by
  rw [remains,allDual,← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  rcases le_or_gt (position t) (position e) with h|h
  · simp [h,not_lt.mpr h]
  simp [h,not_le.mpr h]

theorem credit :
    body G c d e v + remains G c e v = d v + allDual G c v -
      ∑ t, if position e < position t then
        (if G.dst t = v then axisDegree (c t) else 0) +
        (if Sum.inl (G.src t) = v then dual c t else 0) else 0 := by
  rw [body,remains_exact,sub_add_sub_comm]
  congr 1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  by_cases q : position e < position t <;> simp [q]

theorem sum_debit :
    (∑ u : Vertex b m, if address u < address v then
      (if G.dst f = u then axisDegree (c f) else 0) +
      (if Sum.inl (G.src f) = u then dual c f else 0) else 0) = debit G c f v := by
  rw [← sum_filter,sum_add_distrib]
  simp [sum_ite_eq,debit]

theorem before_exact :
    before G c d e v = originalPrefix G c d v -
      ∑ t, if position e < position t then debit G c t v else 0 := by
  rw [before,← sum_filter]
  simp_rw [credit]
  rw [sum_sub_distrib,originalPrefix,← sum_filter]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  by_cases q : position e < position t
  · simpa only [q,if_true,← sum_filter] using sum_debit G c t v
  simp [q]

#print axioms remains_exact
#print axioms credit
#print axioms sum_debit
#print axioms before_exact
end OrderingSign
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
