import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarCleanMaps21

/-! The literal normalized quotient is free on its clean blocks.
Compare both maps on their actual marked free generators, and use
the original RingQuot projection to compare on the entire quotient. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
variable {k : Type} [Field k] {J : ℤ → Type}

private theorem normalizedBlock_high_if_not_unit21 (u : Sigma J) (b : NonemptyBlock21 J)
    (hu : u ∈ b.val) (hne : b ≠ unitBlock21 u) : 2 ≤ b.val.length := by
  by_contra h
  have hp : 0 < b.val.length := List.length_pos_iff.mpr b.property
  have h₁ : b.val.length = 1 := by omega
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp h₁
  have hmem : u ∈ [a] := by rw [← ha]; exact hu
  have e : u = a := List.mem_singleton.mp hmem
  subst a
  exact hne (Subtype.ext ha)

theorem normalizedBlockCleanRead_comp_install21 (u : Sigma J) :
    (normalizedBlockCleanRead21 k u).comp (normalizedBlockCleanInstall21 k u) =
      AlgHom.id k (FreeAlgebra k (CleanBlock21 u)) := by
  apply FreeAlgebra.hom_ext
  funext b
  change normalizedBlockCleanRead21 k u (normalizedBlockCleanInstall21 k u (FreeAlgebra.ι k b)) =
    FreeAlgebra.ι k b
  rw [normalizedBlockCleanInstall_onClean21,normalizedBlockCleanRead_onBlock21,
    normalizedBlockCleanValue_clean21]

theorem normalizedBlockCleanInstall_comp_read_mk21 (u : Sigma J) :
    ((normalizedBlockCleanInstall21 k u).comp (normalizedBlockCleanRead21 k u)).comp
        (normalizedBlockMk21 (k:=k) u) = normalizedBlockMk21 (k:=k) u := by
  apply FreeAlgebra.hom_ext
  funext b
  change normalizedBlockCleanInstall21 k u (normalizedBlockCleanRead21 k u (normalizedBlock21 (k:=k) u b)) =
    normalizedBlock21 (k:=k) u b
  rw [normalizedBlockCleanRead_onBlock21]
  by_cases hu : u ∈ b.val
  · by_cases he : b = unitBlock21 u
    · subst b
      rw [normalizedBlockCleanValue_unit21,map_one,normalizedBlock_unit21]
    · have h := normalizedBlock_high_if_not_unit21 u b hu he
      rw [normalizedBlockCleanValue_high21 u b hu h,map_zero,normalizedBlock_high21 u b hu h]
  · let c : CleanBlock21 u := ⟨b,hu⟩
    have hc : normalizedBlockCleanValue21 k u b = FreeAlgebra.ι k c :=
      normalizedBlockCleanValue_clean21 u c
    rw [hc,normalizedBlockCleanInstall_onClean21]

theorem normalizedBlockCleanInstall_comp_read21 (u : Sigma J) :
    (normalizedBlockCleanInstall21 k u).comp (normalizedBlockCleanRead21 k u) =
      AlgHom.id k (NormalizedBlockAlgebra21 k u) := by
  apply AlgHom.ext
  intro z
  have h : Function.Surjective (normalizedBlockMk21 (k:=k) u) :=
    RingQuot.mkAlgHom_surjective k (BlockUnitRel21 k u)
  obtain ⟨x,rfl⟩ := h z
  exact congrArg (fun F : RawBlockAlgebra21 k J →ₐ[k] NormalizedBlockAlgebra21 k u => F x)
    (normalizedBlockCleanInstall_comp_read_mk21 (k:=k) u)

def normalizedBlockCleanEquiv21 (k : Type) [Field k] (u : Sigma J) :
    NormalizedBlockAlgebra21 k u ≃ₐ[k] FreeAlgebra k (CleanBlock21 u) :=
  AlgEquiv.ofAlgHom (normalizedBlockCleanRead21 k u) (normalizedBlockCleanInstall21 k u)
    (normalizedBlockCleanRead_comp_install21 u) (normalizedBlockCleanInstall_comp_read21 u)

theorem normalizedBlockCleanEquiv_onBlock21 (u : Sigma J) (b : NonemptyBlock21 J) :
    normalizedBlockCleanEquiv21 k u (normalizedBlock21 (k:=k) u b) =
      normalizedBlockCleanValue21 k u b :=
  normalizedBlockCleanRead_onBlock21 u b

theorem normalizedBlockCleanEquiv_symm_onClean21 (u : Sigma J) (b : CleanBlock21 u) :
    (normalizedBlockCleanEquiv21 k u).symm (FreeAlgebra.ι k b) =
      normalizedBlock21 (k:=k) u b.val :=
  normalizedBlockCleanInstall_onClean21 u b

#print axioms normalizedBlockCleanRead_comp_install21
#print axioms normalizedBlockCleanInstall_comp_read_mk21
#print axioms normalizedBlockCleanInstall_comp_read21
#print axioms normalizedBlockCleanEquiv21
#print axioms normalizedBlockCleanEquiv_onBlock21
#print axioms normalizedBlockCleanEquiv_symm_onClean21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
