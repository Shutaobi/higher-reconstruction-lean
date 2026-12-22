import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamSuffixLengths31
import HigherReconstruction.DiagonalWalkMappedScanRows31

/-! A finite partition of the actual two suffix scans, before
and after the original seam insertion, on the same native right
word U. The three paired blocks are displayed separately; no
vanishing of a block and no full cochain sum is claimed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {q r n : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S

private theorem originalResidueGraphRightSuffix_prefixDegree31 {B X : S.supported.Obj}
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (r : ℤ) :
    (originalResidueGraphOldRightPrefix31 S V b P).deg+(r-1) =
      (originalResidueGraphInsertedRightPrefix31 S V b P).deg+r := by
  simp only [originalResidueGraphOldRightPrefix31,originalResidueGraphInsertedRightPrefix31,
    deg_append,deg_cons]
  omega

theorem originalResidueGraphOffAnchor_pairedFacePartition31 {B X Y : S.supported.Obj}
    (f : TermsAt (G) r) (g : TermsAt (G) (r-1))
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (U : Table.Walk S.supported.dg Y X) :
    let A := originalResidueGraphOldRightPrefix31 S V b P
    let B := originalResidueGraphInsertedRightPrefix31 S V b P
    let W := U.map (Table.Graph.right (F))
    ∀ h₀ : A.deg+W.deg+(r-1)+1=n,
      let h₁ : B.deg+W.deg+r+1=n := by
        have hd : A.deg+(r-1)=B.deg+r := originalResidueGraphRightSuffix_prefixDegree31 S V b P r
        omega
      let R := nativeMappedWalkFaceRows31 (Table.Graph.right (F)) g U A h₀
      let Q := nativeMappedWalkFaceRows31 (Table.Graph.right (F)) f U B h₁
      scan g A W h₀ + twist (V.deg+r) (scan f B W h₁) =
        (R.unaryRows.sum+twist (V.deg+r) Q.unaryRows.sum) +
          (R.binaryRows.sum+twist (V.deg+r) Q.binaryRows.sum) +
          (R.terminalRows.sum+twist (V.deg+r) Q.terminalRows.sum) := by
  intro A B W h₀ h₁ R Q
  have hR : scan g A W h₀ = R.unaryRows.sum+R.binaryRows.sum+R.terminalRows.sum :=
    scan_eq_nativeMappedFaceRows31 (Table.Graph.right (F)) g U A h₀
  have hQ : scan f B W h₁ = Q.unaryRows.sum+Q.binaryRows.sum+Q.terminalRows.sum :=
    scan_eq_nativeMappedFaceRows31 (Table.Graph.right (F)) f U B h₁
  have hAdd (x y : ((G).hom (.inr Y) (.inl ())).X n) :
      twist (V.deg+r) (x+y) = twist (V.deg+r) x + twist (V.deg+r) y := by
    by_cases h : (V.deg+r) % 2=0
    · simp [twist,h]
    · simp [twist,h]
      exact add_comm (-y) (-x)
  rw [hR,hQ,hAdd (Q.unaryRows.sum+Q.binaryRows.sum) Q.terminalRows.sum,
    hAdd Q.unaryRows.sum Q.binaryRows.sum]
  abel

#print axioms originalResidueGraphOffAnchor_pairedFacePartition31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
