import HigherReconstruction.OddRoofDiagonal
import HigherReconstruction.HHBarUnfoldCliff

/-! Native period crossing and weight are computed on the ordered
decoration of a word, so re-expanding a degree-preserving exterior
linear map cannot alter this sign. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular
variable {A B : Type*}

def degreePeriod31 (g : A → ℤ) (a : A × ℤ) : ℤ × ℤ := (g a.1,a.2)

theorem originDegreePeriod31 (g : A → ℤ) (w : List (A × ℤ)) :
    origin g w = ((w.map (degreePeriod31 g)).map Prod.fst).sum := by
  simp only [origin,degree,degreePeriod31,List.map_map,Function.comp_def]

theorem periodsDegreePeriod31 (g : A → ℤ) (w : List (A × ℤ)) :
    (w.map Prod.snd).sum = ((w.map (degreePeriod31 g)).map Prod.snd).sum := by
  simp only [degreePeriod31,List.map_map,Function.comp_def]

theorem crossDegreePeriod31 (g : A → ℤ) (w : List (A × ℤ)) :
    cross true g w = cross true (id : ℤ → ℤ) (w.map (degreePeriod31 g)) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [cross,List.map_cons,cross,ih]
    have h : origin g w = origin (id : ℤ → ℤ) (w.map (degreePeriod31 g)) := by
      rw [originDegreePeriod31]
      simp only [origin,degree,List.map_map,Function.comp_def,id]
    rw [h]
    rfl

theorem wordPhaseDegreePeriod31 (g : A → ℤ) (h : B → ℤ)
    (w : List (A × ℤ)) (v : List (B × ℤ))
    (e : v.map (degreePeriod31 h) = w.map (degreePeriod31 g)) :
    cross true h v = cross true g w ∧ degree (wt true h) v = degree (wt true g) w := by
  constructor
  · rw [crossDegreePeriod31 h v,crossDegreePeriod31 g w,e]
  · rw [degree_wt,degree_wt,originDegreePeriod31 h v,originDegreePeriod31 g w,
      charge,charge,periodsDegreePeriod31 h v,periodsDegreePeriod31 g w,e]

#print axioms originDegreePeriod31
#print axioms periodsDegreePeriod31
#print axioms crossDegreePeriod31
#print axioms wordPhaseDegreePeriod31
end HigherReconstruction.Characteristic.Unfold
