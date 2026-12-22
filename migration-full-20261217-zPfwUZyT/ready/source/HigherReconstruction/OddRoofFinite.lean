import HigherReconstruction.OddRoofTails

/-! Finiteness statements concern actual support in the ambient array
space. At a fixed word every homogeneous cochain eventually vanishes in
the filtration (for any M); at fixed weight only finitely many arities
can occur if M is large enough. -/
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
variable {M : ℤ} {j : Side}

theorem local_tail (h : ∀ w, ∃ t ∈ tail P j M s p, f w = t w) : f ∈ tail P j M s p := by
  have h₁ : norm (P.u,0) f := by
    intro w hw
    obtain ⟨t,ht,e⟩ := h w
    rw [e,tail_norm P ht w hw]
  have h₂ : ArrayGraded (wt j.parity P.g) p f := by
    intro w a ha
    obtain ⟨t,ht,e⟩ := h w
    rw [e] at ha
    exact tail_grade P ht _ _ ha
  refine (tail_iff P).mpr ⟨?_,?_⟩
  · cases j with
    | even | odd => exact ⟨h₁,h₂⟩
    | fixed =>
      refine ⟨⟨h₁,h₂⟩,mem_fixed.mpr ((fixed_iff f).mpr ?_)⟩
      intro w
      obtain ⟨t,ht,e⟩ := h w
      rw [e]
      exact (fixed_iff t).mp (mem_fixed.mp ht.1.2) w
  · intro w a ha
    obtain ⟨t,ht,e⟩ := h w
    rw [e] at ha
    exact ((tail_iff P).mp ht).2 _ _ ha

theorem exterior_nonneg (x : E P) : 0 ≤ exterior P x := Nat.cast_nonneg _

variable [CharZero k]

theorem exterior_bound (x : E P) : exterior P x ≤ Fintype.card I := by
  unfold exterior
  apply Int.ofNat_le.mpr
  by_contra! e
  have hz := outside (P.order x.1) e
  have c := P.coefficient_self x.1
  rw [hz,map_zero] at c
  exact zero_ne_one c

theorem exterior_sum (w : List (E P)) :
    0 ≤ degree (exterior P) w ∧
    degree (exterior P) w ≤ (Fintype.card I:ℤ) * w.length := by
  induction w with
  | nil => simp [degree]
  | cons x w ih =>
    change 0 ≤ exterior P x + degree (exterior P) w ∧
      exterior P x + degree (exterior P) w ≤ (Fintype.card I:ℤ) * (x::w).length
    rw [List.length_cons,Nat.cast_succ,mul_add,mul_one,add_comm (_ * _)]
    exact ⟨add_nonneg (exterior_nonneg P x) ih.1,add_le_add (exterior_bound P x) ih.2⟩

theorem exterior_interval (w : List (E P)) (x : E P) :
    -((Fintype.card I:ℤ)*w.length) ≤ changeExt P w x ∧
      changeExt P w x ≤ Fintype.card I := by
  have hx := exterior_nonneg P x
  have hy := exterior_bound P x
  have hw := exterior_sum P w
  unfold changeExt
  omega

theorem arity_bound {w : List (E P)} {x : E P}
    (gf : ArrayGraded (wt mode P.g) p f) (hx : x ∈ (f w).support)
    (hM : (Fintype.card I:ℤ) < M) (hs : weight P M mode w x ≤ s) :
    (w.length:ℤ) ≤ (s+M*(1+p))/(M-Fintype.card I) := by
  apply (Int.le_ediv_iff_mul_le (by omega)).mpr
  rw [weight,change_of_grade P gf hx] at hs
  linarith [(exterior_interval P w x).1]

def cutoff (I : Type*) [Fintype I] (M p : ℤ) (n : ℕ) : ℕ :=
  (-M*(p+1-(n:ℤ))+(Fintype.card I:ℤ)).toNat

theorem word_vanish {m : ℕ} (hf : f ∈ tail P j M ((m:ℤ)+1) p) (w : List (E P))
    (hm : cutoff I M p w.length ≤ m) : f w = 0 := by
  ext z
  change f w z = 0
  by_contra h
  have hz := Finsupp.mem_support_iff.mpr h
  have le := ((tail_iff P).mp hf).2 w z hz
  rw [weight,change_of_grade P (tail_grade P hf) hz] at le
  have e := (exterior_interval P w z).2
  unfold cutoff at hm
  omega

theorem separated (h : ∀ m : ℕ, f ∈ tail P j M ((m:ℤ)+1) p) : f = 0 := by
  funext w
  exact word_vanish P (h _) w le_rfl

#print axioms local_tail
#print axioms exterior_interval
#print axioms arity_bound
#print axioms word_vanish
#print axioms separated
end Prism
end Taylor
end HigherReconstruction.OddRoof
