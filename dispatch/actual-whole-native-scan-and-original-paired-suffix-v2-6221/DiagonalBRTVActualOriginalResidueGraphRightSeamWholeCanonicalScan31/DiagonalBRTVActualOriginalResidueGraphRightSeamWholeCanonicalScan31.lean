import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamSuffixLengths31
import HigherReconstruction.DiagonalWalkMappedScanRowsScalarCanonicalSum31
import HigherReconstruction.DiagonalWalkActualCycles31

/-! The original scan on the identical whole inserted mixed word
is the finite sum at all its canonical positions. Its empty
starting prefix is the one in the genuine original RHS. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
open Table.Walk
open scoped BigOperators
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {q r n : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S

private theorem originalResidueGraphCanonicalScan_tail_congr31 {X Y Z : Unit ⊕ S.supported.Obj}
    (f : TermsAt (G) r) (V : Table.Walk (G) Y Z) {U W : Table.Walk (G) X Y}
    {h : V.deg+U.deg+r+1=n} {h' : V.deg+W.deg+r+1=n} (e : U=W) :
    scan f V U h = scan f V W h' := by
  subst W
  rfl

theorem originalResidueGraphRightSeam_wholeCycleScan_slots31 {B X Y : S.supported.Obj}
    (ζ : Table.Walk.Cycle (G) r)
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (U : Table.Walk S.supported.dg Y X) :
    let W := (originalResidueGraphInsertedRightPrefix31 S V b P).append (U.map (Table.Graph.right (F)))
    let I := nativeWalkLiteralEmbedding31 (G)
    let V₀ := Table.Walk.nil (L:=(G)) (Sum.inl ())
    ∀ h : W.deg+r+1=n,
      let h₀ : V₀.deg+W.deg+r+1=n := by
        change (Table.Walk.nil (L:=(G)) (Sum.inl ())).deg+W.deg+r+1=n
        rw [deg_nil,zero_add,h]
      let h₁ : V₀.deg+(W.map I).deg+r+1=n := by
        change V₀.deg+(W.map I).deg+r+1=n
        rw [deg_map]
        exact h₀
      scan ζ.terms V₀ W h₀ =
        ∑ i : Fin (nativeHochWalkLength31 W),
          nativeScanFaceVectorTotal31 (nativeMappedScanSlotValue31 I ζ.terms
            (nativeHochWalkSlotAt31 W i) V₀ h₁) := by
  intro W I V₀ h h₀ h₁
  have he : W.map I=W := nativeWalkLiteralEmbedding_map31 W
  exact (originalResidueGraphCanonicalScan_tail_congr31 S ζ.terms V₀ he.symm).trans
    (nativeMappedScan_eq_slotTotal_sum31 I ζ.terms W V₀ h₁)

#print axioms originalResidueGraphRightSeam_wholeCycleScan_slots31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
