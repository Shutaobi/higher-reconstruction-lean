import HigherReconstruction.OddRoofBound
import HigherReconstruction.OddRoofLiteral

/-! Simultaneous estimates for every linear functional on arity,
unsuspended internal degree change and exterior degree change. In particular,
these statements do not suppress the grading of the exterior generators. -/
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

def functional (mode : Bool) (c i a : ℤ) (x : E P) : ℤ :=
  c + i * internal P mode x + a * exterior P x

abbrev Bound (mode : Bool) (c i a s : ℤ) (f : Arrays P) :=
  Lower (functional P mode c i a) s f

theorem sum_functional (mode : Bool) (c i a : ℤ) (w : List (E P)) :
    degree (functional P mode c i a) w =
      c * w.length + i * degree (internal P mode) w + a * degree (exterior P) w := by
  induction w with
  | nil => simp [degree]
  | cons x w ih =>
    simp only [List.length_cons,Nat.cast_succ]
    change functional P mode c i a x + degree (functional P mode c i a) w =
      c * ((w.length:ℤ)+1) + i * (internal P mode x + degree (internal P mode) w) +
        a * (exterior P x + degree (exterior P) w)
    rw [ih,functional]
    ring

theorem value (mode : Bool) (c i a : ℤ) (w : List (E P)) (x : E P) :
    functional P mode c i a x - degree (functional P mode c i a) w =
      c * (1-(w.length:ℤ)) + i * changeInt P mode w x + a * changeExt P w x := by
  rw [sum_functional,functional,changeInt,changeExt]
  ring

theorem threshold {M : ℤ} :
    Bound P mode 0 (-M) 1 s f ↔ Taylor.Filtered P M s mode f := by
  simp only [Bound,Lower,value,zero_mul,zero_add,one_mul,Taylor.Filtered,weight]

theorem bound_avg (hf : Bound P mode c i a s f) : Bound P mode c i a s (avg f) :=
  fun w z hz => hf w z (avg_support f w hz)

theorem bound_sparse (hf : Bound P false c i a s f) : Bound P true c i a s (sparse P f) := by
  intro w z hz
  obtain ⟨l,b,rfl,rfl,h⟩ := sparse_origin P hz
  rw [value,List.length_map,(doubled_changes P l b).1,(doubled_changes P l b).2,← value]
  exact hf _ _ h

variable [CharZero k]

theorem bound_restrict (hf : Bound P true c i a s f) : Bound P false c i a s (restrict P f) := by
  intro w z hz
  rw [← restrict_avg P f,Finsupp.mem_support_iff,restrict_coefficient P (avg_fixed f)] at hz
  have h := bound_avg P hf _ _ (Finsupp.mem_support_iff.mpr hz)
  rwa [value,List.length_map,(doubled_changes P w z).1,(doubled_changes P w z).2,← value] at h

theorem product_changes {x y z : E P} (h : z ∈ (mu₁ P [x,y]).support) :
    changeInt P true [x,y] z = 0 ∧ changeExt P [x,y] z = 0 := by
  rw [← dg₁_m,RawDG.m] at h
  obtain ⟨h₁,h₂⟩ := product_support P (a:=x) (b:=y) (c:=z) (Finsupp.support_smul h)
  simp only [changeInt,changeExt,internal,wt,step,one_mul,Palette.g,exterior,degree,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,h₁,h₂]
  constructor <;> omega

theorem bound_mu₁ (c i a : ℤ) : Bound P true c i a (-c) (mu₁ P) := by
  intro w z hz
  match w with
  | [] | [_] | _::_::_::_ => simp [mu₁] at hz
  | [x,y] =>
    obtain ⟨h₁,h₂⟩ := product_changes P hz
    rw [value,h₁,h₂]
    norm_num

theorem bound_mu₀ (c i a : ℤ) : Bound P false c i a (-c) (mu₀ P) := by
  rw [← determined P (mu_base P)]
  exact bound_restrict P (bound_mu₁ P c i a)

theorem bound_oddD (hf : Bound P true c i a s f) (p : ℤ) :
    Bound P true c i a (s-c) (δ (d P) p f) := by
  rw [δ_eval,d,dg₁_m,show s-c = -c+s by omega,differential]
  exact (bound_mu₁ P c i a).brackets hf

theorem bound_evenD (hf : Bound P false c i a s f) (p : ℤ) :
    Bound P false c i a (s-c) (δ (dg₀ P) p f) := by
  rw [δ_eval,dg₀_m,show s-c = -c+s by omega,differential]
  exact (bound_mu₀ P c i a).brackets hf

#print axioms threshold
#print axioms bound_sparse
#print axioms bound_restrict
#print axioms product_changes
#print axioms bound_oddD
#print axioms bound_evenD
end Prism
end Taylor
end HigherReconstruction.OddRoof
