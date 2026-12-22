import HigherReconstruction.HHPrimitiveFrame

/-!
# §4: coefficient-by-coefficient stabilization

This uses the actual integer output degree of a *suspended* word.
The evaluation index max(0,d₀+1−degree w) is the first level retaining
that coefficient. Both the normalized array and each projected coalgebra
map are recovered exactly, including at the initial level.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k R A B X : Type u} [Field k] [Ring R] [Algebra k R] [AddCommGroup X] [Module k X]
  {q p : ℤ} {M : Model k A R} {N : Model k B R} {D : Actions k R X}


theorem visible {g : A → ℤ} {h : B → ℤ} {c : Arrays k A B}
    (gr : Graded g h c) (z : c [] = 0) (w : List A) (vis : q ≤ degree g w) :
    truncateTaylor h q c w = c w := by
  by_cases e : w = []
  · rw [e,truncateTaylor,z,map_zero]
  · exact letterCut_fixed _ _ _ fun b hb => (gr w e b hb).symm ▸ vis

theorem invisible {g : A → ℤ} {h : B → ℤ} {c : Arrays k A B}
    (gr : Graded g h c) (z : c [] = 0) (w : List A) (inv : degree g w < q) :
    truncateTaylor h q c w = 0 := by
  by_cases e : w = []
  · rw [e,truncateTaylor,z,map_zero]
  · exact letterCut_killed _ _ _ fun b hb => (gr w e b hb).symm ▸ inv

theorem seen_coefficient (l : LowerArrow M N q) (z : l.f [] = 0)
    (w : List A) (vis : q+1 ≤ degree M.g w) :
    extract (zeroLift N.g q l.f) w = l.f w := by
  have ez : truncateTaylor N.g (q+1) l.f [] = 0 := by rw [truncateTaylor,z,map_zero]
  rw [zeroLift,extract_expand _ ez,visible l.gr z w vis]

theorem Coherent.trans {r s : ℤ} {f : LowerArrow M N q} {g : LowerArrow M N r}
    {h : LowerArrow M N s} (fg : Coherent f g) (gh : Coherent g h)
    (le : r ≤ q) : Coherent f h := by
  unfold Coherent at *
  rw [← fg,← gh,← LinearMap.comp_assoc,(stages_comp N.g (r+1) (q+1) (by omega)).1]

theorem Coherent.same {r : ℤ} {f : LowerArrow M N q} {g : LowerArrow M N r}
    (fg : Coherent f g) (e : f.f [] = 0) (e' : g.f [] = 0) (le : r ≤ q)
    (w : List A) (vis : q+1 ≤ degree M.g w) : f.f w = g.f w := by
  unfold Coherent at fg
  rw [← seen_coefficient f e w vis,← fg]
  have et : truncateTaylor N.g (r+1) g.f [] = 0 := by rw [truncateTaylor,e',map_zero]
  have ez : truncateTaylor N.g (q+1) (truncateTaylor N.g (r+1) g.f) [] = 0 := by
    rw [truncateTaylor,et,map_zero]
  rw [zeroLift,stage_expand,extract_expand _ ez,
    visible (truncateTaylor_grade M.g N.g _ g.f g.gr) et w vis,visible g.gr e' w (by omega)]

structure Tape (M : Model k A R) (N : Model k B R) (d : ℕ → ℤ) where
  l : ∀ i, LowerArrow M N (d i)
  z : ∀ i, (l i).f [] = 0
  agree : ∀ i, Coherent (l i) (l (i+1))
  slope : ∀ i, d (i+1) = d i-1

namespace Tape
variable {d : ℕ → ℤ} (T : Tape M N d)

include T in
theorem depth (i : ℕ) : d i = d 0-(i:ℤ) := by
  induction i with
  | zero => simp
  | succ i ih => rw [T.slope,ih]; omega

theorem coherent {i j : ℕ} (ij : i ≤ j) : Coherent (T.l i) (T.l j) := by
  induction j,ij using Nat.le_induction with
  | base => exact zeroLift_projects _ _ _
  | succ j _ ih =>
    apply ih.trans (T.agree j)
    rw [T.depth j,T.depth i]
    omega

def first (d : ℕ → ℤ) (g : A → ℤ) (w : List A) := (d 0+1-degree g w).toNat

def limit : Arrays k A B := fun w => (T.l (first d M.g w)).f w

theorem stable (i : ℕ) (w : List A) (seen : d i+1 ≤ degree M.g w) :
    T.limit w = (T.l i).f w := by
  have le : first d M.g w ≤ i := by rw [T.depth] at seen; unfold first; omega
  exact (T.coherent le).same (T.z _) (T.z _) (by rw [T.depth i,T.depth (first d M.g w)]; omega)
    w (by rw [T.depth]; unfold first; omega)

theorem grade : Graded M.g N.g T.limit := fun w e => (T.l (first d M.g w)).gr w e
theorem empty : T.limit [] = 0 := T.z _
theorem strict : Strict M.u N.u T.limit :=
  ⟨(T.l (first d M.g [M.u])).st.unit,fun w hu hn => (T.l (first d M.g w)).st.higher w hu hn⟩
theorem id0 : M.UnaryOnH0 N T.limit := fun a ha => (T.l (first d M.g [a])).id0 a ha

theorem truncate (i : ℕ) : truncateTaylor N.g (d i+1) T.limit =
    truncateTaylor N.g (d i+1) (T.l i).f := by
  funext w
  rcases le_or_gt (d i+1) (degree M.g w) with v | v
  · rw [visible T.grade T.empty w v,visible (T.l i).gr (T.z i) w v,T.stable i w v]
  · rw [invisible T.grade T.empty w v,invisible (T.l i).gr (T.z i) w v]

theorem project (i : ℕ) : (stage N.g (d i+1)).comp (expand T.limit) =
    zeroLift N.g (d i) (T.l i).f := by rw [stage_expand,T.truncate,zeroLift]

end Tape
#print axioms Coherent.same
#print axioms Tape.stable
#print axioms Tape.project
end HigherReconstruction.HHPrimitive

