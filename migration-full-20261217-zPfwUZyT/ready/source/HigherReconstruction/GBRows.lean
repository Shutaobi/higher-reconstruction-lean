import HigherReconstruction.GAComponents
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Eleven path slots and their explicit left multiplication matrices
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted
open Edge
universe u
variable {K B : Type u} [Field K] [Ring B] [Algebra K B]
set_option maxHeartbeats 1800000



abbrev Rows (K : Type u) := Fin 11 → K
abbrev Op (K : Type u) [Field K] := Module.End K (Rows K)

/-- Vertices 1,3,+,- followed by the two paired arrows, then
the return at 3 via + and the paths +→− and −→+. -/
def rowSrc : Fin 11 → V := ![0,2,3,4,2,3,2,4,2,3,4]

def mask (i : V) : Op K where
  toFun x j := if rowSrc j = i then x j else 0
  map_add' := by intro x y;funext j;simp only [Pi.add_apply];split <;> simp
  map_smul' := by intro r x;funext j;simp only [Pi.smul_apply,RingHom.id_apply];split <;> simp

theorem mask_apply (i : V) (x : Rows K) (j : Fin 11) :
    mask i x j = if rowSrc j = i then x j else 0 := rfl

def actU : Op K where
  toFun x := ![0,0,0,0,x 2,0,0,0,x 5,0,0]
  map_add' := by intro x y;funext j;fin_cases j <;> simp
  map_smul' := by intro r x;funext j;fin_cases j <;> simp

def actV' : Op K where
  toFun x := ![0,0,0,0,0,x 1,0,0,0,x 6,0]
  map_add' := by intro x y;funext j;fin_cases j <;> simp
  map_smul' := by intro r x;funext j;fin_cases j <;> simp

def actP : Op K where
  toFun x := ![0,0,0,0,0,0,x 3,0,-x 7,0,0]
  map_add' := by intro x y;funext j;fin_cases j <;> simp;exact add_comm _ _
  map_smul' := by intro r x;funext j;fin_cases j <;> simp

def actQ' : Op K where
  toFun x := ![0,0,0,0,0,0,0,x 1,0,0,x 4]
  map_add' := by intro x y;funext j;fin_cases j <;> simp
  map_smul' := by intro r x;funext j;fin_cases j <;> simp

def seed (K : Type u) [Field K] : Rows K := ![1,1,1,1,0,0,0,0,0,0,0]

theorem orthogonal (i j : V) :
    mask (K:=K) i * mask j = if i = j then mask i else 0 := by
  apply LinearMap.ext
  intro x
  funext l
  by_cases h : i = j
  · subst j;by_cases k : rowSrc l = i <;> simp [Module.End.mul_apply,mask_apply,k]
  · rw [if_neg h,Module.End.mul_apply,mask_apply,mask_apply]
    by_cases h' : rowSrc l = i
    · rw [if_pos h',if_neg (show rowSrc l ≠ j by rw [h'];exact h)];rfl
    · rw [if_neg h'];rfl

#print axioms actP
#print axioms orthogonal
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted

