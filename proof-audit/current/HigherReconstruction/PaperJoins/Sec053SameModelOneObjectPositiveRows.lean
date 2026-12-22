import HigherReconstruction.HHBarConvolution
import HigherReconstruction.DiagonalSelectedObjectwise

noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OneNativeObject

open BarTriangular BarCoderivation BarVariation HHBarMap
open ContactDescent.Small ContactDescent.Small.SelectedCells

universe u
variable {k J R : Type u} [Field k] [Ring R] [Algebra k R]

/-- The only object has exactly the labels of M as its endomorphism labels. -/
def incidence (J : Type u) : Incidence J PUnit.{1} where
  source := fun _ => PUnit.unit
  target := fun _ => PUnit.unit

private theorem path (w : List J) :
    (incidence J).Path PUnit.unit PUnit.unit w := by
  induction w with
  | nil => exact Incidence.Path.nil _
  | cons a w ih => exact Incidence.Path.cons (a := a) rfl rfl ih

/-- Model ignores the empty input; Objectwise records its value explicitly. -/
def positiveRows (M : Model k J R) : Ops k J
  | [] => 0
  | a :: w => M.m (a :: w)

private theorem positiveRows_nonempty (M : Model k J R) (w : List J) (h : w ≠ []) :
    positiveRows M w = M.m w := by
  cases w with
  | nil => exact (h rfl).elim
  | cons a v => rfl

theorem positiveRows_eq_of_uncurved (M : Model k J R) (h : M.m [] = 0) :
    positiveRows M = M.m := by
  funext w
  cases w with
  | nil => exact h.symm
  | cons a v => rfl

/-- In particular the bar used by the actual Taylor equation is unchanged. -/
theorem positiveBar (M : Model k J R) :
    insertionBar M.g (positiveRows M) = M.b := by
  apply HHBarMap.ext_word
  intro w
  rw [Model.b, insertionBar_word, insertionBar_word]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,v,r⟩ hp
  have hv : v ≠ [] := (mem_insertionSites.mp hp).2
  simp only [insertAt, positiveRows_nonempty M v hv]

/-- No degreewise finiteness, shifted second object, or extra unit is used. -/
theorem objectwise (M : Model k J R) (hm : ∀ a, M.m [a] = 0) :
    Objectwise (incidence J) M.g (fun _ => M.u) (positiveRows M) where
  minimal := by
    refine ⟨rfl, hm, ?_, ?_⟩
    · intro w b hb
      cases w with
      | nil => simp [positiveRows] at hb
      | cons a v => exact M.grade (a :: v) (by simp) b hb
    · intro w
      rw [positiveBar]
      exact LinearMap.congr_fun M.square (word w)
  unit_src _ := Subsingleton.elim _ _
  unit_tgt _ := Subsingleton.elim _ _
  unit_degree _ := M.unitGrade
  typed := by
    intro w x y hw a ha
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  off w h := (h ⟨PUnit.unit, PUnit.unit, path w⟩).elim
  lunit a := by
    change M.m [M.u,a] = Finsupp.single a (-1)
    simpa only [Finsupp.single_neg] using M.unitLeft a
  runit a := by
    change M.m [a,M.u] = Finsupp.single a (koszulSign k (M.g a))
    simpa only [Finsupp.smul_single', mul_one] using M.unitRight a
  vanish := by
    intro w hu hlen
    obtain ⟨_, hu⟩ := hu
    change M.u ∈ w at hu
    cases w with
    | nil => rfl
    | cons a v =>
      cases v with
      | nil => exact hm a
      | cons b r =>
        cases r with
        | nil => exact (hlen rfl).elim
        | cons c t => exact M.unitHigher _ hu (by simp)

#print axioms positiveBar
#print axioms objectwise

end HigherReconstruction.HHPrimitive.COS.OneNativeObject
