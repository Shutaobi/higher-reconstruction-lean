import HigherReconstruction.HHAngularCFPrefix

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

def initial : ℤ :=
  axisDegree (c e)
  - axisDegree (c e) * originalPrefix G c d (G.dst e)
  - dual c e * (originalPrefix G c d (.inl (G.src e)) + d (.inl (G.src e)))

def pair : ℤ :=
  axisDegree (c e) * debit G c f (G.dst e) +
    dual c e * (debit G c f (.inl (G.src e)) +
      if G.dst f = .inl (G.src e) then axisDegree (c f) else 0)

theorem operator_exact :
    operator G c d e = initial G c d e +
      ∑ t, if position e < position t then pair G c e t else 0 := by
  simp only [operator,before_exact,body,initial]
  have h :
      (∑ t, if position e < position t then pair G c e t else 0) =
        axisDegree (c e) * (∑ t, if position e < position t then debit G c t (G.dst e) else 0) +
        dual c e * ((∑ t, if position e < position t then debit G c t (.inl (G.src e)) else 0) +
          ∑ t, if position e < position t ∧ G.dst t = .inl (G.src e) then axisDegree (c t) else 0) := by
    rw [← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    by_cases q : position e < position t <;> simp [q,pair]
  rw [h]
  ring

def scored (a b : Vertex b m) (x y : ℤ) : ℤ :=
  x * if address b < address a then y else 0

theorem scored_interchange (a b : Vertex b m) (x y : ℤ) :
    scored a b x y + scored b a y x =
      x*y - if a=b then x*y else 0 := by
  rcases lt_trichotomy (address b) (address a) with h|h|h
  · simp [scored,h,not_lt.mpr h.le,show a≠b from fun e => h.ne (congrArg address e.symm)]
  · obtain rfl := address_injective h
    simp [scored]
  simp [scored,h,not_lt.mpr h.le,show a≠b from fun e => h.ne (congrArg address e),mul_comm]

theorem scored_mixed (a b : Vertex b m) (x y : ℤ) :
    scored a b x y + scored b a y x + y * (if a=b then x else 0) = x*y := by
  rw [scored_interchange]
  split <;> ring

def shared : ℤ := if G.dst e = G.dst f then axisDegree (c e)*axisDegree (c f) else 0

theorem dual_vanish {a : Profile b I} (h : binds G c a) (ne : e ≠ f) :
    (if (Sum.inl (G.src e) : Vertex b m) = .inl (G.src f) then dual c e * dual c f else 0) = 0 := by
  split
  · rename_i s
    have he : c e ≠ none ∨ c f ≠ none := or_iff_not_imp_left.mpr fun u v =>
      ne (h.one _ _ _ rfl (Sum.inl.inj s).symm (not_not.mp u) v)
    cases he with
    | inl v => cases q : c e <;> simp [dual,q] at *; simp [axisDegree]
    | inr v => cases q : c f <;> simp [dual,q] at *; simp [axisDegree]
  rfl

theorem interchange {a : Profile b I} (h : binds G c a) (ne : e ≠ f) :
    pair G c e f + pair G c f e + shared G c e f = 1 := by
  have q := scored_interchange (G.dst e) (G.dst f) (axisDegree (c e)) (axisDegree (c f))
  have r := scored_interchange (Sum.inl (G.src e) : Vertex b m) (.inl (G.src f)) (dual c e) (dual c f)
  rw [dual_vanish G c e f h ne] at r
  have u := scored_mixed (G.dst e) (.inl (G.src f)) (axisDegree (c e)) (dual c f)
  have v := scored_mixed (G.dst f) (.inl (G.src e)) (axisDegree (c f)) (dual c e)
  unfold scored at q r u v
  unfold pair debit shared
  unfold dual at *
  linear_combination q+r+u+v

#print axioms operator_exact
#print axioms scored_interchange
#print axioms scored_mixed
#print axioms dual_vanish
#print axioms interchange
end OrderingSign
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
