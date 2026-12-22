import HigherReconstruction.DiagonalWalkNativeExactCut31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftAnchorRows31

/-! The same native left-anchor row at every canonical cut
of the same left word. The anchor prefix is the actual
prefix map, and the remaining term has the original output
grade, not just a matching arity. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {r n : ℤ} {X : S.supported.Obj} {t : Unit}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "D" => S.supported.dg
local notation "K₀" => originalResidueInSupport31 S
local notation "LC" => Table.single (S.supported.dg.atLabel (K₀))
local notation "I" => Table.Graph.left (F)

theorem originalResidueGraphPrismCutGrade31
    (V : Table.Walk (LC) () t) (P : Table.Walk (G) (.inl t) (.inl ()))
    (U : Table.Walk (D) X (K₀)) (i : Fin (nativeHochWalkLength31 V+1))
    (h : P.deg+V.deg+U.deg+(r-1)=n) :
    let C := nativeHochWalkCutAt31 V i
    (P.append (C.prefixWord.map (I))).deg+C.remainder.deg+U.deg+(r-1)=n := by
  intro C
  have e : (P.append (C.prefixWord.map (I))).deg+C.remainder.deg = P.deg+V.deg := by
    calc
      _ = P.deg+(C.prefixWord.deg+C.remainder.deg) := by rw [deg_append,deg_map,add_assoc]
      _ = _ := congrArg (P.deg+·) C.deg_add31
  exact (congrArg (fun m : ℤ => m+U.deg+(r-1)) e).trans h

def originalResidueGraphPrismCutRow31 (f : TermsAt (G) r)
    (V : Table.Walk (LC) () t) (P : Table.Walk (G) (.inl t) (.inl ()))
    (U : Table.Walk (D) X (K₀)) (i : Fin (nativeHochWalkLength31 V+1))
    (h : P.deg+V.deg+U.deg+(r-1)=n) :
    ((G).hom (.inr X) (.inl ())).X n :=
  let C := nativeHochWalkCutAt31 V i
  originalResidueGraphLeftAnchorRow31 S f C.remainder (P.append (C.prefixWord.map (I))) U
    (originalResidueGraphPrismCutGrade31 S V P U i h)

#print axioms originalResidueGraphPrismCutGrade31
#print axioms originalResidueGraphPrismCutRow31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
