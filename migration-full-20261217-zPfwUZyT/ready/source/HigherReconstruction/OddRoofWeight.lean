import HigherReconstruction.OddRoofBasis
import HigherReconstruction.HHBarDiscNetwork

/-! σ-character and actual bigrading, separately from the comparison on
cohomology. The final theorem applies to the pre-existing graph arrays,
not a hypothesis asserting that the correction is invariant. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k T : Type*} [Field k]
set_option maxHeartbeats 600000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold

theorem push_sign (z : Letters k (T × ℤ)) (a : T × ℤ) :
    push id chargeQ z a = koszulSign k a.2 * z a := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,Finsupp.add_apply,hx,hy,Finsupp.add_apply,mul_add]
  | single b c =>
    rw [push_single,id_eq,Finsupp.single_apply,Finsupp.single_apply]
    split
    · subst a; exact mul_comm _ _
    · rw [mul_zero]

theorem push_double (z : Letters k (T × ℤ)) (a : T × ℤ) :
    push twice zeroQ z (twice a) = z a := by
  classical
  have inj : Function.Injective (twice (T:=T)) := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    simp only [twice,Prod.mk.injEq] at h ⊢
    exact ⟨h.1,by omega⟩
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,Finsupp.add_apply,hx,hy,Finsupp.add_apply]
  | single b c =>
    rw [push_single,zeroQ,sign_zero,mul_one,Finsupp.single_apply,Finsupp.single_apply]
    simp only [inj.eq_iff]

theorem fixed_of_parity {f : Co k (T × ℤ)}
    (hf : ∀ w, ∀ a ∈ (f w).support, a.2 ≡ degree chargeQ w [ZMOD 2]) : Fixed f := by
  rw [fixed_iff]
  intro w
  apply Finsupp.ext
  intro a
  rw [push_sign,Finsupp.smul_apply,smul_eq_mul]
  by_cases h : a ∈ (f w).support
  · rw [sign_congr (hf w a h)]
  · simp only [Finsupp.mem_support_iff,not_not] at h
    rw [h,mul_zero,mul_zero]

theorem lifted_fixed {g : T → ℤ} {p : ℤ} {f : Co k T} (hf : Parity g g p f) :
    Fixed (lift true g g p f) := by
  apply fixed_of_parity
  intro w a ha
  have h := (hf.support true w a ha).2.2
  simpa only [step,one_mul,charge,degree,chargeQ] using h

theorem lifted_base {g : T → ℤ} {p : ℤ} {f : Co k T} (hf : Parity g g p f) :
    rel twice zeroQ 0 (lift false g g p f) (lift true g g p f) := by
  have h : (push twice zeroQ : Letters k (T × ℤ) →ₗ[k] Letters k (T × ℤ)) = Characteristic.Unfold.double := by
    apply Finsupp.lhom_ext
    intro a r
    rw [push_single,zeroQ,sign_zero,mul_one,double_single]
    rfl
  intro w
  rw [deg_zero,zero_add,sign_zero,one_smul,h,← hf.restrict]
  rfl

variable {I : Type*} [Fintype I] [DecidableEq I] [CharZero k]
variable (P : Palette k I)

theorem restrict_coefficient {f : Co k (P.S × ℤ)} (hf : Fixed f)
    (w : List (P.S × ℤ)) (a : P.S × ℤ) :
    restrict P f w a = f (w.map twice) (twice a) := by
  have h := strict P hf w
  rw [deg_zero,zero_add,sign_zero,one_smul] at h
  rw [← h,push_double]

/-- Exterior degree and internal degree before suspension. -/
def exterior (x : P.S × ℤ) : ℤ := P.size x.1
def internal (d : Bool) (x : P.S × ℤ) : ℤ := wt d P.g x + 1
def changeExt (w : List (P.S × ℤ)) (x : P.S × ℤ) := exterior P x - degree (exterior P) w
def changeInt (d : Bool) (w : List (P.S × ℤ)) (x : P.S × ℤ) :=
  internal P d x - degree (internal P d) w
def weight (M : ℤ) (d : Bool) (w : List (P.S × ℤ)) (x : P.S × ℤ) :=
  -M * changeInt P d w x + changeExt P w x

omit [CharZero k] in
theorem q_degree (w : List (P.S × ℤ)) :
    degree (internal P true) w = degree (exterior P) w + degree chargeQ w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    change internal P true x + degree (internal P true) w =
      (exterior P x + degree (exterior P) w) + (x.2 + degree chargeQ w)
    rw [ih,internal,wt,step,one_mul,Palette.g,exterior]
    omega

omit [CharZero k] in
theorem character (w : List (P.S × ℤ)) (x : P.S × ℤ) :
    changeInt P true w x - changeExt P w x = x.2 - degree chargeQ w := by
  rw [changeInt,changeExt,q_degree,internal,wt,step,one_mul,Palette.g,exterior]
  omega

omit [CharZero k] in
theorem bidegree_fixed {f : Co k (P.S × ℤ)}
    (h : ∀ w, ∀ a ∈ (f w).support, Even (changeInt P true w a - changeExt P w a)) :
    Fixed f := by
  apply fixed_of_parity
  intro w a ha
  have t := h w a ha
  rw [character] at t
  obtain ⟨n,e⟩ := t
  unfold Int.ModEq
  omega

omit [CharZero k] in
theorem doubled_changes (w : List (P.S × ℤ)) (x : P.S × ℤ) :
    changeInt P true (w.map twice) (twice x) = changeInt P false w x ∧
    changeExt P (w.map twice) (twice x) = changeExt P w x := by
  have e : internal P true ∘ twice = internal P false := by
    funext a; rw [Function.comp_apply,internal,internal,doubled_degree]
  have z : exterior P ∘ twice = exterior P := rfl
  have ea : internal P true (twice x) = internal P false x := congrFun e x
  have za : exterior P (twice x) = exterior P x := rfl
  simp only [changeInt,changeExt,degree,List.map_map,e,z,ea,za,and_self]

def Filtered (M s : ℤ) (d : Bool) (f : Co k (P.S × ℤ)) :=
  ∀ w, ∀ a ∈ (f w).support, s ≤ weight P M d w a

theorem restrict_filtered {M s : ℤ} {f : Co k (P.S × ℤ)} (hf : Fixed f)
    (h : Filtered P M s true f) : Filtered P M s false (restrict P f) := by
  intro w a ha
  rw [Finsupp.mem_support_iff,restrict_coefficient P hf] at ha
  have t := h _ _ (Finsupp.mem_support_iff.mpr ha)
  rwa [weight,(doubled_changes P w a).1,(doubled_changes P w a).2] at t

/-- The actual arrays in the graph lane (all effective summands in each
arity, arbitrary signed weights). No MC equation or identification of
the analytic sum with these arrays is used to obtain invariance. -/
theorem network_fixed (N : Graph.Network P) :
    Fixed (lift true P.g P.g 1 N.m) ∧
    restrict P (lift true P.g P.g 1 N.m) = lift false P.g P.g 1 N.m :=
  ⟨lifted_fixed N.grade,determined P (lifted_base N.grade)⟩

#print axioms lifted_fixed
#print axioms lifted_base
#print axioms bidegree_fixed
#print axioms restrict_filtered
#print axioms network_fixed
end Taylor
end HigherReconstruction.OddRoof
