import HigherReconstruction.OddRoofHomBounds

/-! Exact support in an unsuspended bidegree and arity. Arity
is indexed by ℤ to express the zero target of an arity-zero homotopy. -/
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

def Slice (mode : Bool) (n u e : ℤ) (f : Arrays P) : Prop :=
  ∀ w, ∀ z ∈ (f w).support,
    (w.length:ℤ) = n ∧ changeInt P mode w z = u ∧ changeExt P w z = e

theorem slice_test :
    Slice P mode n u e f ↔ ∀ c i a : ℤ, Bound P mode c i a (c*(1-n)+i*u+a*e) f := by
  constructor
  · intro h c i a w z hz
    obtain ⟨h₁,h₂,h₃⟩ := h w z hz
    rw [value,h₁,h₂,h₃]
  · intro h w z hz
    have h' (c i a : ℤ) := h c i a w z hz
    simp only [value] at h'
    have h₁ := h' 1 0 0
    have h₂ := h' (-1) 0 0
    have h₃ := h' 0 1 0
    have h₄ := h' 0 (-1) 0
    have h₅ := h' 0 0 1
    have h₆ := h' 0 0 (-1)
    simp only [one_mul,neg_one_mul,zero_mul] at h₁ h₂ h₃ h₄ h₅ h₆
    omega

theorem slice_negative (hf : Slice P mode n u e f) (hn : n < 0) : f = 0 := by
  funext w; ext z
  change f w z = 0
  by_contra hz
  have h := (hf _ _ (Finsupp.mem_support_iff.mpr hz)).1
  omega

theorem slice_sum (hf : Slice P mode n u e f) (ht : Slice P mode n u e t) :
    Slice P mode n u e (f+t) :=
  (slice_test P).mpr fun c i a =>
    ((slice_test P).mp hf c i a).add ((slice_test P).mp ht c i a)

theorem slice_threshold {M : ℤ} (hf : Slice P mode n u e f) :
    Taylor.Filtered P M (-M*u+e) mode f := by
  intro w z hz
  obtain ⟨_,hu,he⟩ := hf w z hz
  rw [weight,hu,he]

theorem sum_internal (mode : Bool) (w : List (E P)) :
    degree (internal P mode) w = degree (wt mode P.g) w + w.length := by
  induction w with
  | nil => simp [degree]
  | cons x w ih =>
    change (wt mode P.g x + 1) + degree (internal P mode) w =
      (wt mode P.g x + degree (wt mode P.g) w) + ((x::w).length : ℤ)
    rw [ih,List.length_cons,Nat.cast_succ]
    omega

theorem change_of_grade (gf : ArrayGraded (wt mode P.g) p f) {w : List (E P)} {z : E P}
    (hz : z ∈ (f w).support) : changeInt P mode w z = p+1-w.length := by
  rw [changeInt,sum_internal,internal,gf w z hz]
  omega

theorem slice_grade (hf : Slice P mode n u e f) : ArrayGraded (wt mode P.g) (u+n-1) f := by
  intro w z hz
  obtain ⟨a,b,_⟩ := hf w z hz
  rw [changeInt,sum_internal,internal,a] at b
  omega

theorem slice_fixed (hf : Slice P true n u e f) (hp : Even (u-e)) : Fixed f := by
  apply bidegree_fixed P
  intro w z hz
  rwa [(hf w z hz).2.1,(hf w z hz).2.2]

theorem slice_avg (hf : Slice P mode n u e f) : Slice P mode n u e (avg f) :=
  fun w z hz => hf w z (avg_support f w hz)

theorem slice_bracket {v b m q : ℤ} (hf : Slice P mode n u e f) (ht : Slice P mode m v b t) :
    Slice P mode (n+m-1) (u+v) (e+b) (bracket (wt mode P.g) p q f t) := by
  apply (slice_test P).mpr
  intro c i a
  rw [show c*(1-(n+m-1))+i*(u+v)+a*(e+b) =
    c*(1-n)+i*u+a*e+(c*(1-m)+i*v+a*b) by ring]
  exact ((slice_test P).mp hf c i a).brackets ((slice_test P).mp ht c i a)

variable [CharZero k]

theorem slice_restrict (hf : Slice P true n u e f) : Slice P false n u e (restrict P f) :=
  (slice_test P).mpr fun c i a => bound_restrict P ((slice_test P).mp hf c i a)

theorem slice_back (hf : Slice P false n u e f) (p : ℤ) :
    Slice P true n u e (back P p f) :=
  (slice_test P).mpr fun c i a => bound_back P ((slice_test P).mp hf c i a) p

theorem slice_evenD (hf : Slice P false n u e f) (p : ℤ) :
    Slice P false (n+1) u e (δ (dg₀ P) p f) := by
  apply (slice_test P).mpr
  intro c i a
  rw [show c*(1-(n+1))+i*u+a*e = c*(1-n)+i*u+a*e-c by ring]
  exact bound_evenD P ((slice_test P).mp hf c i a) p

theorem slice_oddD (hf : Slice P true n u e f) (p : ℤ) :
    Slice P true (n+1) u e (δ (d P) p f) := by
  apply (slice_test P).mpr
  intro c i a
  rw [show c*(1-(n+1))+i*u+a*e = c*(1-n)+i*u+a*e-c by ring]
  exact bound_oddD P ((slice_test P).mp hf c i a) p

theorem slice_K (hf : Slice P true n u e f) :
    Slice P true (n-1) u e (K P f) := by
  apply (slice_test P).mpr
  intro c i a
  rw [show c*(1-(n-1))+i*u+a*e = c*(1-n)+i*u+a*e+c by ring]
  exact bound_K P ((slice_test P).mp hf c i a)

theorem slice_fixedH (hf : Slice P true n u e f) (p : ℤ) :
    Slice P true (n-1) u e (fixedH P p f) := by
  apply (slice_test P).mpr
  intro c i a
  rw [show c*(1-(n-1))+i*u+a*e = c*(1-n)+i*u+a*e+c by ring]
  exact bound_fixedH P ((slice_test P).mp hf c i a) p

theorem slice_totalH (hf : Slice P true n u e f) (p : ℤ) :
    Slice P true (n-1) u e (totalH P p f) := by
  apply (slice_test P).mpr
  intro c i a
  rw [show c*(1-(n-1))+i*u+a*e = c*(1-n)+i*u+a*e+c by ring]
  exact bound_totalH P ((slice_test P).mp hf c i a) p

theorem totalH_nullary (hf : Slice P true 0 u e f) (p : ℤ) : totalH P p f = 0 :=
  slice_negative P (slice_totalH P hf p) (by decide)

#print axioms slice_test
#print axioms slice_grade
#print axioms slice_bracket
#print axioms slice_restrict
#print axioms slice_back
#print axioms slice_evenD
#print axioms slice_oddD
#print axioms slice_K
#print axioms slice_fixedH
#print axioms slice_totalH
#print axioms totalH_nullary
end Prism
end Taylor
end HigherReconstruction.OddRoof
