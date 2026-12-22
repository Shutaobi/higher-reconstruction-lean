import HigherReconstruction.HHBarWindowTower

/-!
# §4: the transition from PᵣE to a shallower cut, on the nose

The Taylor coefficients of the vertical map have no higher terms. Its
unary map just forgets letters below the new cutoff. The chain equation
is proved from the two-stage factorization, not by commuting the raw
inclusion with the entire bar differential.
-/
namespace HigherReconstruction.HHBarMap.DGSide
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}


variable {B : Type u} {E : Model k B R}

variable (P) (c : ℤ)

open HigherReconstruction.BarStageRestriction

variable (t : Transition E M)


open HigherReconstruction.HHPrimitive
variable {c} {b q r s : ℤ} {I J K : Type u}
  {N : Model k I R} {L : Model k J R} {O : Model k K R}
  (w : Window E N q) (v : Window E L r) (z : Window E O s)


noncomputable def cutLetters (k : Type u) [Field k] (g : B → ℤ) (q r : ℤ) :
    Letters k (Cut.Index g q) →ₗ[k] Letters k (Cut.Index g r) :=
  (Cut.clip k g r).comp (Cut.raw k g q)

theorem cutLetters_single (g : B → ℤ) (a : Cut.Index g q) :
    cutLetters k g q r (Finsupp.single a 1) = Cut.clip k g r (Finsupp.single a.val 1) := by
  rw [cutLetters,LinearMap.comp_apply,Cut.raw_single]

theorem cutLetters_grade (g : B → ℤ) :
    Graded (Cut.grade g q) (Cut.grade g r) (Cut.straight (cutLetters k g q r)) := by
  apply Cut.straight_grade
  intro a b hb
  rw [cutLetters_single] at hb
  exact Cut.down_grade g r [a.val] (by simp) b hb |>.trans (by simp [degree,Cut.grade])

theorem cutLetters_unit (E : Model k B R) (hq : q ≤ -1) (hr : r ≤ -1) :
    cutLetters k E.g q r (Finsupp.single (Cut.unit E hq) 1) =
      Finsupp.single (Cut.unit E hr) 1 := by
  rw [cutLetters_single]
  exact Cut.clip_single E.g r E.u (Cut.unit E hr).property _

variable (E) (m : ∀ a, E.m [a] = 0) (hq : q ≤ -1) (hr : r ≤ -1) (hs : s ≤ -1)

theorem cutLetters_expand :
    expand (Cut.straight (cutLetters k E.g q r)) =
      windowBetween (Cut.window E m hq) (Cut.window E m hr) := by
  change _ = (expand (Cut.down k E.g r)).comp (expand (Cut.up k E.g q))
  rw [Cut.down,Cut.up,Cut.straight_expand,Cut.straight_expand,Cut.straight_expand]
  apply LinearMap.ext
  intro x
  change diagonal (cutLetters k E.g q r) x =
    ((diagonal (Cut.clip k E.g r)).comp (diagonal (Cut.raw k E.g q))) x
  rw [diagonal_comp]
  rfl

noncomputable def cutBetween (h : q ≤ r) :
    Transition (Cut.model E m hq) (Cut.model E m hr) where
  f := Cut.straight (cutLetters k E.g q r)
  grade := cutLetters_grade E.g
  strict := Cut.straight_strict _ (cutLetters_unit E hq hr)
  id0 a _ := Cut.proj_clip E hr (Cut.raw k E.g q (Finsupp.single a 1))
  amap := by
    rw [cutLetters_expand E m hq hr]
    exact windowBetween_chain _ _ h

theorem cutBetween_expand (h : q ≤ r) :
    expand (cutBetween E m hq hr h).f =
      windowBetween (Cut.window E m hq) (Cut.window E m hr) := cutLetters_expand _ _ _ _

theorem cutBetween_projection (h : q ≤ r) :
    (expand (cutBetween E m hq hr h).f).comp (expand (Cut.projection E m hq).f) =
      expand (Cut.projection E m hr).f := by
  rw [cutBetween_expand]
  exact windowBetween_projection _ _ h

theorem cutBetween_comp (h : q ≤ r) (h' : r ≤ s) :
    (expand (cutBetween E m hr hs h').f).comp (expand (cutBetween E m hq hr h).f) =
      expand (cutBetween E m hq hs (h.trans h')).f := by
  rw [cutBetween_expand,cutBetween_expand,cutBetween_expand]
  exact windowBetween_comp _ _ _ h h'

theorem cutBetween_id : expand (cutBetween E m hq hq (le_refl _)).f = LinearMap.id := by
  rw [cutBetween_expand,windowBetween_id]

variable {E}

theorem cutBetween_natural (hc : c-1 ≤ -1) (hb : b-1 ≤ -1) (h : c ≤ b) :
    (P.cutMap h).toLinearMap.comp (P.windowTaylor t (Cut.window E m hc)) =
      (P.windowTaylor t (Cut.window E m hb)).comp
        (expand (cutBetween E m hc hb (sub_le_sub_right h 1)).f) := by
  rw [cutBetween_expand]
  exact P.windowTaylor_natural t _ _ h

#print axioms cutBetween
#print axioms cutBetween_projection
#print axioms cutBetween_comp
#print axioms cutBetween_natural
end HigherReconstruction.HHBarMap.DGSide


