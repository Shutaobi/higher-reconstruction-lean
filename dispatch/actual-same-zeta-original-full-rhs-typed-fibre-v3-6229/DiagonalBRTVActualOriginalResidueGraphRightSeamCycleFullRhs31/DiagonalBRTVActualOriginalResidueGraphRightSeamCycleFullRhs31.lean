import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamSuffixLengths31
import HigherReconstruction.DiagonalWalkMappedScanRows31
import HigherReconstruction.DiagonalWalkActualCycles31

/-! The actual normalized cocycle equation on the whole inserted
mixed word. The compared old and inserted words give the same
coefficient degree. The original front face is retained, and the
remaining complete original scan is partitioned into finite rows.
No face is asserted to be closed separately. -/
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

private abbrev originalResidueGraphFullScanIdentity31 : (G).Embedding (G) :=
  ⟨(fun x : Unit ⊕ S.supported.Obj => x),(G).identity⟩

private theorem originalResidueGraphFullScanIdentity_map31 {X Y : Unit ⊕ S.supported.Obj}
    (U : Table.Walk (G) X Y) : U.map (originalResidueGraphFullScanIdentity31 S) = U := by
  induction U with
  | nil => rfl
  | cons a U ih => exact congrArg (fun w => Table.Walk.cons a w) ih

private theorem originalResidueGraphFullScanTail_congr31 {X Y Z : Unit ⊕ S.supported.Obj}
    (f : TermsAt (G) r) (V : Table.Walk (G) Y Z) {U W : Table.Walk (G) X Y}
    {h : V.deg+U.deg+r+1=n} {h' : V.deg+W.deg+r+1=n} (e : U=W) :
    scan f V U h = scan f V W h' := by
  subst W
  rfl

theorem originalResidueGraphRightSeam_fullDegree31 {B X Y : S.supported.Obj}
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (U : Table.Walk S.supported.dg Y X) (r : ℤ) :
    ((originalResidueGraphOldRightPrefix31 S V b P).append (U.map (Table.Graph.right (F)))).deg+(r-1) =
      ((originalResidueGraphInsertedRightPrefix31 S V b P).append (U.map (Table.Graph.right (F)))).deg+r := by
  simp only [originalResidueGraphOldRightPrefix31,originalResidueGraphInsertedRightPrefix31,
    deg_append,deg_cons]
  omega

theorem originalResidueGraphRightSeam_cycleFullRhsNormalized31 {B X Y : S.supported.Obj}
    (ζ : Table.Walk.Cycle (G) r)
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (U : Table.Walk S.supported.dg Y X) :
    let A := originalResidueGraphOldRightPrefix31 S V b P
    let B := originalResidueGraphInsertedRightPrefix31 S V b P
    let U₀ : Table.Walk (G) (.inr Y) (.inr X) := U.map (Table.Graph.right (F))
    let W₀ : Table.Walk (G) (.inr Y) (.inl ()) := A.append U₀
    let W : Table.Walk (G) (.inr Y) (.inl ()) := B.append U₀
    ∀ h₀ : W₀.deg+(r-1)=n,
      let hW : W.deg+r=n := (originalResidueGraphRightSeam_fullDegree31 S V b P U r).symm.trans h₀
      let h₁ : W.deg+r+1=n+1 := congrArg (·+1) hW
      let J := originalResidueGraphFullScanIdentity31 S
      let V₀ := Table.Walk.nil (L:=(G)) (Sum.inl ())
      let hR : V₀.deg+(W.map J).deg+r+1=n+1 := by
        change (Table.Walk.nil (L:=(G)) (Sum.inl ())).deg+(W.map J).deg+r+1=n+1
        rw [deg_nil,zero_add,deg_map,hW]
      let R₀ : NativeMappedScanFaceRows31 (((G).hom (.inr Y) (.inl ())).X (n+1)) :=
        nativeMappedWalkFaceRows31 J ζ.terms W V₀ hR
      ((G).hom (.inr Y) (.inl ())).d n (twist (V.deg+r-1) (ζ.terms W hW)) =
        twist (V.deg+r-1) (Table.Walk.front (L:=(G)) (x:=.inr Y) (y:=.inl ()) (n:=n+1) ζ.terms W h₁ +
          (R₀.unaryRows.sum+R₀.binaryRows.sum+R₀.terminalRows.sum)) := by
  intro A B U₀ W₀ W h₀ hW h₁ J V₀ hR R₀
  have hV : V₀.deg+W.deg+r+1=n+1 := by
    change (Table.Walk.nil (L:=(G)) (Sum.inl ())).deg+W.deg+r+1=n+1
    rw [deg_nil,zero_add,hW]
  have hs : scan ζ.terms V₀ W hV = scan ζ.terms V₀ (W.map J) hR :=
    originalResidueGraphFullScanTail_congr31 S ζ.terms V₀
      (originalResidueGraphFullScanIdentity_map31 S W).symm
  have hr : scan ζ.terms V₀ (W.map J) hR = R₀.unaryRows.sum+R₀.binaryRows.sum+R₀.terminalRows.sum :=
    scan_eq_nativeMappedFaceRows31 J ζ.terms W V₀ hR
  have hc : ((G).hom (.inr Y) (.inl ())).d n (ζ.terms W hW) =
      Table.Walk.front (L:=(G)) (x:=.inr Y) (y:=.inl ()) (n:=n+1) ζ.terms W h₁ + scan ζ.terms V₀ W hV := ζ.cycle W hW
  calc
    _ = twist (V.deg+r-1) (((G).hom (.inr Y) (.inl ())).d n (ζ.terms W hW)) :=
      twist_map (((G).hom (.inr Y) (.inl ())).d n) (V.deg+r-1) (ζ.terms W hW)
    _ = twist (V.deg+r-1) (Table.Walk.front (L:=(G)) (x:=.inr Y) (y:=.inl ()) (n:=n+1) ζ.terms W h₁ + scan ζ.terms V₀ W hV) :=
      congrArg (twist (V.deg+r-1)) hc
    _ = _ := congrArg (fun x : ((G).hom (.inr Y) (.inl ())).X (n+1) =>
      twist (V.deg+r-1) (Table.Walk.front (L:=(G)) (x:=.inr Y) (y:=.inl ()) (n:=n+1) ζ.terms W h₁+x))
      (hs.trans hr)

#print axioms originalResidueGraphRightSeam_fullDegree31
#print axioms originalResidueGraphRightSeam_cycleFullRhsNormalized31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
