import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamRightSuffixRows31
import HigherReconstruction.DiagonalWalkMappedScanRowsLiteralImage31

/-! The whole actual words contain, in order, the true prefix
rows followed by exactly the mapped native right rows used in
the existing paired suffix partition. This statement compares
lists, so it neither reorders rows nor introduces a sign. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {q r n : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S

private theorem originalResidueGraphWholeRight_index31 {X Y : S.supported.Obj}
    (A : Table.Walk (G) (.inr X) (.inl ())) (U : Table.Walk S.supported.dg Y X)
    (h : A.deg+(U.map (Table.Graph.right (F))).deg+r+1=n) :
    (Table.Walk.nil (L:=(G)) (Sum.inl ())).deg+
      ((A.append (U.map (Table.Graph.right (F)))).map (nativeWalkLiteralEmbedding31 (G))).deg+r+1=n := by
  rw [deg_nil,zero_add,deg_map,deg_append]
  exact h

def originalResidueGraphWholeRightRows31 {X Y : S.supported.Obj}
    (f : TermsAt (G) r) (A : Table.Walk (G) (.inr X) (.inl ())) (U : Table.Walk S.supported.dg Y X)
    (h : A.deg+(U.map (Table.Graph.right (F))).deg+r+1=n) :
    NativeMappedScanFaceRows31 (((G).hom (.inr Y) (.inl ())).X n) :=
  nativeMappedWalkFaceRows31 (nativeWalkLiteralEmbedding31 (G)) f (A.append (U.map (Table.Graph.right (F))))
    (Table.Walk.nil (L:=(G)) (Sum.inl ())) (originalResidueGraphWholeRight_index31 S A U h)

def originalResidueGraphWholeRightPrefixRows31 {X Y : S.supported.Obj}
    (f : TermsAt (G) r) (A : Table.Walk (G) (.inr X) (.inl ())) (U : Table.Walk S.supported.dg Y X)
    (h : A.deg+(U.map (Table.Graph.right (F))).deg+r+1=n) :
    NativeMappedScanFaceRows31 (((G).hom (.inr Y) (.inl ())).X n) :=
  nativeMappedWalkPrefixFaceRows31 (nativeWalkLiteralEmbedding31 (G)) f A (U.map (Table.Graph.right (F)))
    (Table.Walk.nil (L:=(G)) (Sum.inl ())) (originalResidueGraphWholeRight_index31 S A U h)

theorem originalResidueGraphWholeRightRows_ordered31 {X Y : S.supported.Obj}
    (f : TermsAt (G) r) (A : Table.Walk (G) (.inr X) (.inl ())) (U : Table.Walk S.supported.dg Y X)
    (h : A.deg+(U.map (Table.Graph.right (F))).deg+r+1=n) :
    originalResidueGraphWholeRightRows31 S f A U h =
      (originalResidueGraphWholeRightPrefixRows31 S f A U h).concat31
        (nativeMappedWalkFaceRows31 (Table.Graph.right (F)) f U A h) := by
  let I := nativeWalkLiteralEmbedding31 (G)
  let R := Table.Graph.right (F)
  let Z := Table.Walk.nil (L:=(G)) (Sum.inl ())
  let T := U.map R
  have h₀ : Z.deg+((A.append T).map I).deg+r+1=n :=
    originalResidueGraphWholeRight_index31 S A U h
  have hA : Z.append (A.map I)=A := nativeWalkLiteralEmbedding_map31 A
  have hI : A.deg+(T.map I).deg+r+1=n := by
    rw [deg_map]
    exact h
  have hS : nativeMappedWalkFaceRows31 I f T (Z.append (A.map I))
      (nativeMappedWalkSuffixDegree31 I A T Z h₀) = nativeMappedWalkFaceRows31 R f U A h :=
    (nativeMappedWalkFaceRows_prefix_congr31 I f T (hW:=hI) hA).trans
      (nativeMappedWalkFaceRows_ofLiteralImage31 R f U A h hI)
  exact (nativeMappedWalkFaceRows_append31 I f A T Z h₀).trans (congrArg
    (fun Q => (originalResidueGraphWholeRightPrefixRows31 S f A U h).concat31 Q) hS)

theorem originalResidueGraphOffAnchor_wholeRows_suffixPair31 {B X Y : S.supported.Obj}
    (f : TermsAt (G) r) (g : TermsAt (G) (r-1))
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (U : Table.Walk S.supported.dg Y X) :
    let A := originalResidueGraphOldRightPrefix31 S V b P
    let B := originalResidueGraphInsertedRightPrefix31 S V b P
    let W := U.map (Table.Graph.right (F))
    ∀ (h₀ : A.deg+W.deg+(r-1)+1=n) (h₁ : B.deg+W.deg+r+1=n),
      originalResidueGraphWholeRightRows31 S g A U h₀ =
        (originalResidueGraphWholeRightPrefixRows31 S g A U h₀).concat31
          (nativeMappedWalkFaceRows31 (Table.Graph.right (F)) g U A h₀) ∧
      originalResidueGraphWholeRightRows31 S f B U h₁ =
        (originalResidueGraphWholeRightPrefixRows31 S f B U h₁).concat31
          (nativeMappedWalkFaceRows31 (Table.Graph.right (F)) f U B h₁) := by
  intro A B W h₀ h₁
  exact ⟨originalResidueGraphWholeRightRows_ordered31 S g A U h₀,
    originalResidueGraphWholeRightRows_ordered31 S f B U h₁⟩

#print axioms originalResidueGraphWholeRightRows_ordered31
#print axioms originalResidueGraphOffAnchor_wholeRows_suffixPair31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
