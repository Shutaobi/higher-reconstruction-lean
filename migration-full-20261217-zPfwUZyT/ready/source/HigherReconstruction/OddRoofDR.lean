import HigherReconstruction.OddRoofComplete
import HigherReconstruction.OddRoofLie
import HigherReconstruction.OddRoofTailQuasi

/-! Concrete input to Dolgushev–Rogers, arXiv:1407.6735v2, Thm 1.1
(equivalently Thm 2.2 after shifting as in Remark 2.3). Here the Lie
grading is unshifted: MC elements have degree 1. This file checks
the hypotheses; no simplicial claim is postulated here. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
variable (P : Palette k I)

variable {mode : Bool} {p c i a s n u e : ℤ} {f t : Arrays P}
variable {M q r b : ℤ} {j : Side} {h : Arrays P}

abbrev br (j : Side) := bracket (wt j.parity P.g) (k:=k)

theorem tail_bracket (hf : f ∈ tail P j M s p) (ht : t ∈ tail P j M b q) :
    br P j p q f t ∈ tail P j M (s+b) (p+q) := by
  have n := (tail_norm P hf).brackets (g:=wt j.parity P.g) (p:=p) (q:=q) (tail_norm P ht)
  have a := bracket_form (tail_grade P hf) (tail_grade P ht)
  apply (tail_iff P).mpr
  refine ⟨?_,weight_bracket P ((tail_iff P).mp hf).2 ((tail_iff P).mp ht).2⟩
  cases j with
  | even | odd => exact ⟨n,a⟩
  | fixed =>
    exact ⟨⟨n,a⟩,mem_fixed.mpr (fixed_bracket P (mem_fixed.mp hf.1.2)
      (mem_fixed.mp ht.1.2) p q)⟩

variable [CharZero k]

/-- The explicit graded identities are on the underlying homogeneous arrays.
Each tail is a submodule. The completion is the actual comparison map to
the inverse limit of the quotient modules, not an abstract isomorphism. -/
structure FilteredLie (j : Side) (M : ℤ) : Prop where
  descending : ∀ {p s r : ℤ}, r ≤ s → tail P j M s p ≤ tail P j M r p
  first : ∀ p : ℤ, layer P j M p 0 = ⊤
  complete : ∀ p : ℤ, Function.Bijective (toLimit P j M p)
  stable : ∀ {p s f}, f ∈ tail P j M s p → dAt P j p f ∈ tail P j M s (p+1)
  square : ∀ {p f}, f ∈ Pos P j M p → dAt P j (p+1) (dAt P j p f) = 0
  bilinear : ∀ p q f t, bracketL (wt j.parity P.g) p q f t = br P j p q f t
  compatibility : ∀ {p q s b f t}, f ∈ tail P j M s p → t ∈ tail P j M b q →
    br P j p q f t ∈ tail P j M (s+b) (p+q)
  skew : ∀ p q f t, br P j p q f t = -(koszulSign k (p*q) • br P j q p t f)
  jacobi : ∀ {p q r f t h}, f ∈ Pos P j M p → t ∈ Pos P j M q → h ∈ Pos P j M r →
    br P j p (q+r) f (br P j q r t h) =
      br P j (p+q) r (br P j p q f t) h +
        koszulSign k (p*q) • br P j q (p+r) t (br P j p r f h)
  derivation : ∀ {p q f t}, f ∈ Pos P j M p → t ∈ Pos P j M q →
    dAt P j (p+q) (br P j p q f t) =
      br P j (p+1) q (dAt P j p f) t + koszulSign k p • br P j p (q+1) f (dAt P j q t)

theorem filtered_lie (j : Side) (M : ℤ) : FilteredLie P j M where
  descending := fun h => tail_mono P h
  first := fun _ => layer_zero P
  complete := fun _ => ⟨toLimit_injective P,toLimit_surjective P⟩
  stable := fun h => tail_d P h
  square := fun h => tail_square P h
  bilinear := bracketL_eval _
  compatibility := fun hf ht => tail_bracket P hf ht
  skew := skew _
  jacobi := fun hf ht hh => jacobi (tail_grade P hf) (tail_grade P ht) (tail_grade P hh)
  derivation := fun hf ht => δ_derivation (raw P j) (tail_grade P hf) (tail_grade P ht)

/-- Strict morphism: all Taylor coefficients above the first are zero.
The linear term is a genuine chain quasi-isomorphism on each F^s. -/
structure DRData (j l : Side) (M : ℤ) (R : Module.End k (Arrays P)) : Prop where
  source : FilteredLie P j M
  target : FilteredLie P l M
  linear : ∀ s, TailQuasi P j l M s R
  brackets : ∀ {p q f t}, f ∈ Pos P j M p → t ∈ Pos P j M q →
    R (br P j p q f t) = br P l p q (R f) (R t)

theorem inclusion_DR (M : ℤ) : DRData P .fixed .odd M LinearMap.id where
  source := filtered_lie P _ M
  target := filtered_lie P _ M
  linear := fixed_every_tail P M
  brackets := fun _ _ => rfl

theorem literal_DR (M : ℤ) : DRData P .fixed .even M (restrict P) where
  source := filtered_lie P _ M
  target := filtered_lie P _ M
  linear := literal_every_tail P M
  brackets := fun hf ht =>
    restrict_bracket P (mem_fixed.mp hf.1.2) (mem_fixed.mp ht.1.2) _ _

def curvature (j : Side) (f : Arrays P) : Arrays P :=
  dAt P j 1 f + (2:k)⁻¹ • br P j 1 1 f f

def MC (j : Side) (M : ℤ) (f : Arrays P) : Prop := f ∈ Pos P j M 1 ∧ curvature P j f = 0

theorem map_curvature {l : Side} {R : Module.End k (Arrays P)} (D : DRData P j l M R)
    (hf : f ∈ Pos P j M 1) : curvature P l (R f) = R (curvature P j f) := by
  rw [curvature,curvature,(D.linear 1).chain,map_add,map_smul,D.brackets hf hf]

theorem map_MC {l : Side} {R : Module.End k (Arrays P)} (D : DRData P j l M R)
    (hf : MC P j M f) : MC P l M (R f) :=
  ⟨(D.linear 1).preserves hf.1,by rw [map_curvature P D hf.1,hf.2,map_zero]⟩

#print axioms tail_bracket
#print axioms filtered_lie
#print axioms inclusion_DR
#print axioms literal_DR
#print axioms map_curvature
#print axioms map_MC
end Prism
end Taylor
end HigherReconstruction.OddRoof
