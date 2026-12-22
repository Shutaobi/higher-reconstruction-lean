import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamSuffixLengths31

/-! Off-anchor positions in the actual appended right word are
enumerated without inspecting letter values. Each old suffix
position and its new successor come from one native right index.
This does not identify the cochain values of the two faces. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {q : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S

def originalResidueGraphOffAnchorPos31 {X Y : S.supported.Obj}
    (V : Table.Walk (G) (.inr X) (.inl ())) (U : Table.Walk S.supported.dg Y X) :
    Fin (nativeHochWalkLength31 U) ≃
      {j : Fin (nativeHochWalkLength31 (V.append (U.map (Table.Graph.right (F))))) //
        nativeHochWalkLength31 V ≤ j.val} where
  toFun i := by
    refine ⟨⟨nativeHochWalkLength31 V+i.val,?_⟩,?_⟩
    · rw [nativeHochWalkLength_append31,nativeHochWalkLength_map31]
      have hi := i.isLt
      omega
    · change nativeHochWalkLength31 V ≤ nativeHochWalkLength31 V+i.val
      omega
  invFun j := by
    refine ⟨j.val.val-nativeHochWalkLength31 V,?_⟩
    have hlen : nativeHochWalkLength31 (V.append (U.map (Table.Graph.right (F)))) =
        nativeHochWalkLength31 V+nativeHochWalkLength31 U :=
      (nativeHochWalkLength_append31 V (U.map (Table.Graph.right (F)))).trans
        (congrArg (fun t : ℕ => nativeHochWalkLength31 V+t)
          (nativeHochWalkLength_map31 (Table.Graph.right (F)) U))
    have h₁ : j.val.val < nativeHochWalkLength31 V+nativeHochWalkLength31 U :=
      (congrArg (fun t : ℕ => j.val.val<t) hlen).mp j.val.isLt
    have h₂ := j.property
    omega
  left_inv i := by
    apply Fin.ext
    change nativeHochWalkLength31 V+i.val-nativeHochWalkLength31 V=i.val
    omega
  right_inv j := by
    apply Subtype.ext
    apply Fin.ext
    change nativeHochWalkLength31 V+(j.val.val-nativeHochWalkLength31 V)=j.val.val
    have hj := j.property
    omega

theorem originalResidueGraphOffAnchor_pos_terminal31 {X Y : S.supported.Obj}
    (V : Table.Walk (G) (.inr X) (.inl ())) (U : Table.Walk S.supported.dg Y X)
    (i : Fin (nativeHochWalkLength31 U)) :
    ((originalResidueGraphOffAnchorPos31 S V U) i).val.val+1 =
        nativeHochWalkLength31 (V.append (U.map (Table.Graph.right (F)))) ↔
      i.val+1=nativeHochWalkLength31 U := by
  change nativeHochWalkLength31 V+i.val+1 =
    nativeHochWalkLength31 (V.append (U.map (Table.Graph.right (F)))) ↔ _
  rw [nativeHochWalkLength_append31,nativeHochWalkLength_map31]
  omega

theorem originalResidueGraphOffAnchor_pos_succ31 {B X Y : S.supported.Obj}
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (U : Table.Walk S.supported.dg Y X)
    (i : Fin (nativeHochWalkLength31 U)) :
    ((originalResidueGraphOffAnchorPos31 S (originalResidueGraphInsertedRightPrefix31 S V b P)
        U) i).val.val =
      ((originalResidueGraphOffAnchorPos31 S (originalResidueGraphOldRightPrefix31 S V b P)
        U) i).val.val+1 := by
  change nativeHochWalkLength31 (originalResidueGraphInsertedRightPrefix31 S V b P)+i.val =
    nativeHochWalkLength31 (originalResidueGraphOldRightPrefix31 S V b P)+i.val+1
  obtain ⟨ho,hn⟩ := originalResidueGraphOffAnchor_prefix_lengths31 S V b P
  rw [ho,hn]
  omega

#print axioms originalResidueGraphOffAnchorPos31
#print axioms originalResidueGraphOffAnchor_pos_terminal31
#print axioms originalResidueGraphOffAnchor_pos_succ31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
