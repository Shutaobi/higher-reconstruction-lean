import HigherReconstruction.DiagonalSection31CFOriginalARRTWWholeFactorInjective31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidClosureProject31
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! The actual whole factor of the original ordered one-aerial/two-ground
ARRTW compactification. This is the single centered moment-one parent
for every face, not the closure of a choice of signed ground collars.
The two entries at which an invariant triple can collapse will be read
relative to these coordinates. No smooth structure is inferred here. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoUpper31 : CFDoubleLabels31 0 2 := .inl 0
def cf31COneTwoLower31 : CFDoubleLabels31 0 2 := .inr (.inl 0)
def cf31COneTwoGround31 (j : Fin 2) : CFDoubleLabels31 0 2 := .inr (.inr j)

def cf31COneTwoParentAt31 (w : CF31ARRTWEllipsoidProduct31 0 2)
    (i : CFDoubleLabels31 0 2) : ℝ × ℝ :=
  (w (cf31ARRTWWholeRetained31 0 2)).val ⟨i,Finset.mem_univ _⟩

theorem cf31COneTwoParentAt_continuous31 (i : CFDoubleLabels31 0 2) :
    Continuous (fun w : CF31ARRTWEllipsoidProduct31 0 2 => cf31COneTwoParentAt31 w i) := by
  let S := cf31ARRTWWholeRetained31 0 2
  have hv : Continuous (fun z : CF31ARRTWEllipsoid (↥S.val) => z.val) := by
    unfold cf31ARRTWEllipsoidTopology31
    exact continuous_induced_dom
  let j : ↥S.val := ⟨i,Finset.mem_univ _⟩
  have hp : Continuous (fun w : CF31ARRTWEllipsoidProduct31 0 2 => w S) :=
    continuous_apply S
  have he : Continuous (fun z : ↥S.val → ℝ × ℝ => z j) := continuous_apply j
  exact he.comp (hv.comp hp)

theorem cf31COneTwoParentAt_chamber31 (w : CF31ARRTWEllipsoidProduct31 0 2)
    (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 0 2) :
    cf31COneTwoParentAt31 w cf31COneTwoLower31 =
        bar (cf31COneTwoParentAt31 w cf31COneTwoUpper31) ∧
    (cf31COneTwoParentAt31 w (cf31COneTwoGround31 0)).2 = 0 ∧
    (cf31COneTwoParentAt31 w (cf31COneTwoGround31 1)).2 = 0 ∧
    0 ≤ (cf31COneTwoParentAt31 w cf31COneTwoUpper31).2 ∧
    (cf31COneTwoParentAt31 w (cf31COneTwoGround31 0)).1 ≤
      (cf31COneTwoParentAt31 w (cf31COneTwoGround31 1)).1 := by
  let X := CF31ARRTWEllipsoidProduct31 0 2
  let p (q : X) := cf31COneTwoParentAt31 q cf31COneTwoUpper31
  let c (q : X) := cf31COneTwoParentAt31 q cf31COneTwoLower31
  let g (j : Fin 2) (q : X) := cf31COneTwoParentAt31 q (cf31COneTwoGround31 j)
  let C : Set X := {q | c q = bar (p q) ∧ (g 0 q).2 = 0 ∧ (g 1 q).2 = 0 ∧
    0 ≤ (p q).2 ∧ (g 0 q).1 ≤ (g 1 q).1}
  have hp : Continuous p := cf31COneTwoParentAt_continuous31 _
  have hc : Continuous c := cf31COneTwoParentAt_continuous31 _
  have hg (j : Fin 2) : Continuous (g j) := cf31COneTwoParentAt_continuous31 _
  have hbar : Continuous (fun q => bar (p q)) := hp.fst.prodMk hp.snd.neg
  have hC : IsClosed C :=
    (isClosed_eq hc hbar).inter ((isClosed_eq (hg 0).snd continuous_const).inter
      ((isClosed_eq (hg 1).snd continuous_const).inter ((isClosed_le continuous_const hp.snd).inter
        (isClosed_le (hg 0).fst (hg 1).fst))))
  have hA : Set.range (cf31ARRTWOpenEllipsoid31 (b:=0) (m:=2)) ⊆ C := by
    rintro _ ⟨U,rfl⟩
    let V := cf31ARRTWOpenCentred U
    have e (i : CFDoubleLabels31 0 2) :
        cf31COneTwoParentAt31 (cf31ARRTWOpenEllipsoid31 U) i = cf31DoubleOpenPoint V i :=
      cf31ARRTWOpenEllipsoid_wholeRead31 U i
    change cf31COneTwoParentAt31 _ cf31COneTwoLower31 =
      bar (cf31COneTwoParentAt31 _ cf31COneTwoUpper31) ∧
      (cf31COneTwoParentAt31 _ (cf31COneTwoGround31 0)).2 = 0 ∧
      (cf31COneTwoParentAt31 _ (cf31COneTwoGround31 1)).2 = 0 ∧
      0 ≤ (cf31COneTwoParentAt31 _ cf31COneTwoUpper31).2 ∧
      (cf31COneTwoParentAt31 _ (cf31COneTwoGround31 0)).1 ≤
        (cf31COneTwoParentAt31 _ (cf31COneTwoGround31 1)).1
    simp only [e]
    exact ⟨rfl,rfl,rfl,(V.positive 0).le,(V.ordered (show (0 : Fin 2) < 1 by decide)).le⟩
  exact closure_minimal hA hC hw

def cf31COneTwoParentX31 (w : CF31ARRTWEllipsoidProduct31 0 2) : ℝ :=
  (cf31COneTwoParentAt31 w cf31COneTwoUpper31).1 -
    ((cf31COneTwoParentAt31 w (cf31COneTwoGround31 0)).1 +
      (cf31COneTwoParentAt31 w (cf31COneTwoGround31 1)).1) / 2

def cf31COneTwoParentH31 (w : CF31ARRTWEllipsoidProduct31 0 2) : ℝ :=
  (cf31COneTwoParentAt31 w cf31COneTwoUpper31).2

def cf31COneTwoParentD31 (w : CF31ARRTWEllipsoidProduct31 0 2) : ℝ :=
  (cf31COneTwoParentAt31 w (cf31COneTwoGround31 1)).1 -
    (cf31COneTwoParentAt31 w (cf31COneTwoGround31 0)).1

private theorem cf31COneTwoParent_sum31 (w : CF31ARRTWEllipsoidProduct31 0 2)
    (f : ℝ × ℝ → ℝ) :
    (∑ i, f ((w (cf31ARRTWWholeRetained31 0 2)).val i)) =
      f (cf31COneTwoParentAt31 w cf31COneTwoUpper31) +
      (f (cf31COneTwoParentAt31 w cf31COneTwoLower31) +
        (f (cf31COneTwoParentAt31 w (cf31COneTwoGround31 0)) +
          f (cf31COneTwoParentAt31 w (cf31COneTwoGround31 1)))) := by
  let S := cf31ARRTWWholeRetained31 0 2
  let E : CFDoubleLabels31 0 2 ≃ ↥S.val :=
    { toFun := fun i => ⟨i,Finset.mem_univ _⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun i => Subtype.ext rfl }
  calc
    _ = ∑ i : CFDoubleLabels31 0 2, f (cf31COneTwoParentAt31 w i) :=
      (Equiv.sum_comp E (fun j => f ((w S).val j))).symm
    _ = _ := by
      change (∑ i : Fin 1 ⊕ (Fin 1 ⊕ Fin 2), f (cf31COneTwoParentAt31 w i)) = _
      simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two,
        cf31COneTwoUpper31, cf31COneTwoLower31, cf31COneTwoGround31]

/-- Native ordered parent: both inequalities are weak precisely because
the open chamber is being closed, and the two ordered ground slots are
retained individually. -/
theorem cf31COneTwoParent_spherical31 (w : CF31ARRTWEllipsoidProduct31 0 2)
    (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 0 2) :
    0 ≤ cf31COneTwoParentH31 w ∧ 0 ≤ cf31COneTwoParentD31 w ∧
      (cf31COneTwoParentX31 w)^2 + 2*(cf31COneTwoParentH31 w)^2 +
        (cf31COneTwoParentD31 w)^2/2 = 1 := by
  obtain ⟨hc,hq₀,hq₁,hH,hord⟩ := cf31COneTwoParentAt_chamber31 w hw
  let a := (cf31COneTwoParentAt31 w cf31COneTwoUpper31).1
  let b := cf31COneTwoParentH31 w
  let u := (cf31COneTwoParentAt31 w (cf31COneTwoGround31 0)).1
  let v := (cf31COneTwoParentAt31 w (cf31COneTwoGround31 1)).1
  let d := cf31COneTwoParentD31 w
  have hsum := (cf31COneTwoParent_sum31 w Prod.fst).symm.trans
    (w (cf31ARRTWWholeRetained31 0 2)).property.1
  have hsq := (cf31COneTwoParent_sum31 w (fun z => z.1^2+z.2^2)).symm.trans
    (w (cf31ARRTWWholeRetained31 0 2)).property.2.2
  rw [hc] at hsum
  rw [hc,hq₀,hq₁] at hsq
  change a + (a + (u+v)) = 0 at hsum
  change a^2+b^2 + (a^2+(-b)^2 + (u^2+0^2 + (v^2+0^2))) = 1 at hsq
  have hX : a-(u+v)/2 = 2*a := by linarith only [hsum]
  have hu : u = -a-d/2 := by
    change u = -a-(v-u)/2
    linarith only [hsum]
  have hv : v = -a+d/2 := by
    change v = -a+(v-u)/2
    linarith only [hsum]
  refine ⟨hH,sub_nonneg.mpr hord,?_⟩
  change (a-(u+v)/2)^2 + 2*b^2 + d^2/2 = 1
  rw [hX]
  rw [hu,hv] at hsq
  nlinarith only [hsq]

#print axioms cf31COneTwoParentAt_continuous31
#print axioms cf31COneTwoParentAt_chamber31
#print axioms cf31COneTwoParent_spherical31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
