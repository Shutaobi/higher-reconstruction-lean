import HigherReconstruction.JTSingle

/-!
# Any test space has its canonical grading concentrated in degree zero
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X Y : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
namespace Joint
namespace Canonical

variable (k V)

def degreeZero : Discrete k V where
  C i := if i=0 then ⊤ else ⊥
  proj i := if i=0 then LinearMap.id else 0
  image := by
    intro i x
    by_cases h : i=0 <;> simp [h]
  onPiece := by
    intro m x hx i
    by_cases hm : m=0
    · subst m
      by_cases hi : i=0
      · subst i;simp
      · simp [hi,Ne.symm hi]
    · have hz : x=0 := by simpa [hm] using hx
      simp [hz]
  cover := by
    apply top_unique
    exact le_iSup_of_le 0 (by simp)
  nonpos := by
    intro i x hi hx
    simpa [ne_of_gt hi] using hx
  d := 0
  sq _ := rfl
  shift _ := Submodule.zero_mem _

theorem single : Single (degreeZero k V) 0 := by
  intro l i hi x hx
  have hz : x=0 := by
    change x ∈ (if i=(0:ℤ) then (⊤ : Submodule k V) else ⊥) at hx
    simpa only [if_neg hi,Submodule.mem_bot] using hx
  rw [hz,map_zero]

variable {k V}

def comul (p : V →ₗ[k] V⊗[k]V) :
    Chain ((degreeZero k V).tensor (degreeZero k V)).pc (degreeZero k V).pc where
  f := transpose p
  graded := by
    intro i x hx
    by_cases h : i=0
    · subst i
      exact single k V _
    · have h0 : Single ((degreeZero k V).tensor (degreeZero k V)) 0 :=
        (single k V).tensor (single k V)
      rw [h0.other h hx,map_zero]
      exact Submodule.zero_mem _
  comm := by
    intro x
    have h0 : Single ((degreeZero k V).tensor (degreeZero k V)) 0 :=
      (single k V).tensor (single k V)
    rw [h0.d_zero,map_zero,(single k V).d_zero]

#print axioms single
#print axioms comul
end Canonical
end Joint
end HigherReconstruction.PCDual
