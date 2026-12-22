import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedBlockRing21

/-! Exact clean-block reads on the original normalized quotient. The
unit block maps to one, every other degenerate generator to zero, and
each clean block to its corresponding free generator. The two
directional maps are defined here; their composites are separate. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
variable {k : Type} [Field k] {J : ℤ → Type}

abbrev CleanBlock21 (u : Sigma J) := {b : NonemptyBlock21 J // u ∉ b.val}

def normalizedBlockCleanValue21 (k : Type) [Field k] (u : Sigma J) (b : NonemptyBlock21 J) :
    FreeAlgebra k (CleanBlock21 u) := by
  classical
  exact if h : u ∈ b.val then (if b = unitBlock21 u then 1 else 0)
    else FreeAlgebra.ι k ⟨b,h⟩

theorem normalizedBlockCleanValue_unit21 (u : Sigma J) :
    normalizedBlockCleanValue21 k u (unitBlock21 u) = 1 := by
  have h : u ∈ (unitBlock21 u).val := List.mem_singleton.mpr rfl
  rw [normalizedBlockCleanValue21,dif_pos h,if_pos rfl]

theorem normalizedBlockCleanValue_high21 (u : Sigma J) (b : NonemptyBlock21 J)
    (hu : u ∈ b.val) (hn : 2 ≤ b.val.length) : normalizedBlockCleanValue21 k u b = 0 := by
  have e : b ≠ unitBlock21 u := by
    intro h
    have h₁ : b.val.length = 1 :=
      (congrArg (fun c : NonemptyBlock21 J => c.val.length) h).trans rfl
    omega
  rw [normalizedBlockCleanValue21,dif_pos hu,if_neg e]

theorem normalizedBlockCleanValue_clean21 (u : Sigma J) (b : CleanBlock21 u) :
    normalizedBlockCleanValue21 k u b.val = FreeAlgebra.ι k b := by
  rw [normalizedBlockCleanValue21,dif_neg b.property]

def normalizedBlockCleanRead21 (k : Type) [Field k] (u : Sigma J) :
    NormalizedBlockAlgebra21 k u →ₐ[k] FreeAlgebra k (CleanBlock21 u) :=
  normalizedBlockEval21 (k:=k) u (normalizedBlockCleanValue21 k u)
    (normalizedBlockCleanValue_unit21 u) (normalizedBlockCleanValue_high21 u)

def normalizedBlockCleanInstall21 (k : Type) [Field k] (u : Sigma J) :
    FreeAlgebra k (CleanBlock21 u) →ₐ[k] NormalizedBlockAlgebra21 k u :=
  FreeAlgebra.lift k fun b => normalizedBlock21 (k:=k) u b.val

theorem normalizedBlockCleanRead_onBlock21 (u : Sigma J) (b : NonemptyBlock21 J) :
    normalizedBlockCleanRead21 k u (normalizedBlock21 (k:=k) u b) =
      normalizedBlockCleanValue21 k u b :=
  normalizedBlockEval_onBlock21 (k:=k) u (normalizedBlockCleanValue21 k u)
    (normalizedBlockCleanValue_unit21 u) (normalizedBlockCleanValue_high21 u) b

theorem normalizedBlockCleanInstall_onClean21 (u : Sigma J) (b : CleanBlock21 u) :
    normalizedBlockCleanInstall21 k u (FreeAlgebra.ι k b) = normalizedBlock21 (k:=k) u b.val :=
  FreeAlgebra.lift_ι_apply (R:=k) _ b

#print axioms normalizedBlockCleanValue_unit21
#print axioms normalizedBlockCleanValue_high21
#print axioms normalizedBlockCleanValue_clean21
#print axioms normalizedBlockCleanRead_onBlock21
#print axioms normalizedBlockCleanInstall_onClean21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
