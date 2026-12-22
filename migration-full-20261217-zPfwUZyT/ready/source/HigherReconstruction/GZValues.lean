import HigherReconstruction.GZRead
import HigherReconstruction.GZPotential

/-!
# The potential and moment-map differential on actual path coefficients
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree)
open HigherReconstruction.Moser
open scoped TensorProduct Classical
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J) (e : I)

/-- Coefficient of ∂ₐW. This can only see paths of original arrows,
starting at the target of a. The coefficient of length m reads exactly
the length m+1 component of W. -/
def gradient (W : Series k J) (a : J) (p : (gamma q).Path) : k :=
  if p.start = q.dst a then
    read original (fun w => dCyc (fun _ => 1) a W w.length w) p.arrows
  else 0

/-- The two signed terms of the moment map, including loops. -/
def bracket (k : Type u) [Field k] (s : Finset J) (i : I) (p : (gamma q).Path) : k :=
  if p.start = i then read double (moment q k i s) p.arrows else 0

theorem gradient_miss {W : Series k J} (h : Normal q W)
    (a : J) (p : (gamma q).Miss e) :
    gradient q W a p.val = gradient q (cut q e W) a p.val := by
  unfold gradient
  split
  · apply read_restrict _ _ original (survives q e) (survives_original q e) p
    intro w hw
    have ht := project_potential q e (fun _ => 1) a (W:=W)
      (fun n => atLeastTwo q n (h n))
    unfold cut
    rw [←ht,eraseSeries,erase_value,if_pos hw]
  · rfl

theorem bracket_miss (s : Finset J) (i : I) (p : (gamma q).Miss e) :
    bracket q k s i p.val = bracket q k (s.filter (survives q e)) i p.val := by
  unfold bracket
  split
  · apply read_restrict _ _ double (survives (doubled q) e) (survives_double q e) p
    intro w hw
    rw [←moment_projection q e,erase_value,if_pos hw]
  · rfl

theorem gradient_letter (W : Series k J) (a : J) (p : (gamma q).Path)
    (hs : p.start = q.dst a) (w : List J) (hw : p.arrows = w.map original) :
    gradient q W a p = deriv k a (W (w.length + 1)) w := by
  have hi : Function.Injective (original (I:=I) (J:=J)) := by
    intro x y h; exact Sum.inl.inj (Sum.inl.inj h)
  rw [gradient,if_pos hs,hw,read_map hi]
  rfl

theorem bracket_letters (s : Finset J) (i : I) (p : (gamma q).Path)
    (hs : p.start = i) (w : List (J ⊕ J)) (hw : p.arrows = w.map double) :
    bracket q k s i p = moment q k i s w := by
  have hi : Function.Injective (double (I:=I) (J:=J)) := by
    intro x y h; exact Sum.inl.inj h
  rw [bracket,if_pos hs,hw,read_map hi]

#print axioms gradient_miss
#print axioms bracket_miss
#print axioms gradient_letter
#print axioms bracket_letters
end HigherReconstruction.PCDual.GZ
