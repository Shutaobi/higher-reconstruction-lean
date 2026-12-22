import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31
import HigherReconstruction.DiagonalWalkNativeHochArityGauge31

/-! Actual original right-suffix prefixes before and after the
single insertion of the closed marked seam. The right piece
is the same native word in the same right inclusion. Its lengths
are computed using the native Hochschild arity function. -/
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

def originalResidueGraphOldRightPrefix31 {B X : S.supported.Obj}
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) : Table.Walk (G) (.inr X) (.inl ()) :=
  V.append (Table.Walk.cons (p:=q)
    (show ((G).hom (.inr B) (.inl ())).X q from b) (P.map (Table.Graph.right (F))))

def originalResidueGraphInsertedRightPrefix31 {B X : S.supported.Obj}
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) : Table.Walk (G) (.inr X) (.inl ()) :=
  V.append (Table.Walk.cons (p:=0) (Table.Graph.seam (F) ()).val
    (Table.Walk.cons (p:=q)
      (show ((G).hom (.inr B) (.inr (K₀))).X q from b) (P.map (Table.Graph.right (F)))))

theorem originalResidueGraphOffAnchor_rightLength31 {X Y : S.supported.Obj}
    (U : Table.Walk S.supported.dg X Y) :
    nativeHochWalkLength31 (U.map (Table.Graph.right (F)))=nativeHochWalkLength31 U ∧
      (U.map (Table.Graph.right (F))).deg=U.deg :=
  ⟨nativeHochWalkLength_map31 (Table.Graph.right (F)) U,deg_map (Table.Graph.right (F)) U⟩

theorem originalResidueGraphOffAnchor_prefix_lengths31 {B X : S.supported.Obj}
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) :
    nativeHochWalkLength31 (originalResidueGraphOldRightPrefix31 S V b P) =
        nativeHochWalkLength31 V+1+nativeHochWalkLength31 P ∧
      nativeHochWalkLength31 (originalResidueGraphInsertedRightPrefix31 S V b P) =
        nativeHochWalkLength31 V+2+nativeHochWalkLength31 P := by
  constructor
  · unfold originalResidueGraphOldRightPrefix31
    rw [nativeHochWalkLength_append31,nativeHochWalkLength_cons31,nativeHochWalkLength_map31]
    omega
  · unfold originalResidueGraphInsertedRightPrefix31
    rw [nativeHochWalkLength_append31,nativeHochWalkLength_cons31,
      nativeHochWalkLength_cons31,nativeHochWalkLength_map31]
    omega

#print axioms originalResidueGraphOffAnchor_rightLength31
#print axioms originalResidueGraphOffAnchor_prefix_lengths31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
