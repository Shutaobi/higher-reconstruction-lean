import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftSeamCollapse31

/-! Typed coefficient reads for the two original seam orientations.
Each name fixes its source and output grade before the sign pair
is formed. Both theorems read the exact same mixed slot. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {p r n : ℤ} {Y : S.supported.Obj}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S

def originalResidueGraphAdjacentLeftCollapseAt31
    (f : TermsAt (G) r) (V : Table.Walk (G) (.inl ()) (.inl ()))
    (a : (S.supported.dg.hom (K₀) (K₀)).X p)
    (W : Table.Walk (G) (.inr Y) (.inr (K₀)))
    (h : V.deg+(p-1+W.deg)+r=n) : ((G).hom (.inr Y) (.inl ())).X n :=
  collapse f V (p:=p) (q:=0) (d:=.inl ()) (u₀:=.inr (K₀))
    (show ((G).hom (.inl ()) (.inl ())).X p from a) (Table.Graph.seam (F) ()).val W (by omega)

def originalResidueGraphAdjacentRightCollapseAt31
    (f : TermsAt (G) r) (V : Table.Walk (G) (.inl ()) (.inl ()))
    (a : (S.supported.dg.hom (K₀) (K₀)).X p)
    (W : Table.Walk (G) (.inr Y) (.inr (K₀)))
    (h : V.deg+(p-1+W.deg)+r=n) : ((G).hom (.inr Y) (.inl ())).X n :=
  collapse f V (p:=0) (q:=p) (d:=.inr (K₀)) (u₀:=.inr (K₀))
    (Table.Graph.seam (F) ()).val
    (show ((G).hom (.inr (K₀)) (.inr (K₀))).X p from a) W (by omega)

def originalResidueGraphAdjacentMixedSlotAt31
    (f : TermsAt (G) r) (V : Table.Walk (G) (.inl ()) (.inl ()))
    (a : (S.supported.dg.hom (K₀) (K₀)).X p)
    (W : Table.Walk (G) (.inr Y) (.inr (K₀)))
    (h : V.deg+(p-1+W.deg)+r=n) : ((G).hom (.inr Y) (.inl ())).X n :=
  Slot f V W (p:=p) h (show ((G).hom (.inr (K₀)) (.inl ())).X p from a)

theorem originalResidueGraphAdjacentLeftCollapseAt_read31
    (f : TermsAt (G) r) (V : Table.Walk (G) (.inl ()) (.inl ()))
    (a : (S.supported.dg.hom (K₀) (K₀)).X p)
    (W : Table.Walk (G) (.inr Y) (.inr (K₀)))
    (h : V.deg+(p-1+W.deg)+r=n) :
    originalResidueGraphAdjacentLeftCollapseAt31 S f V a W h =
      twist (V.deg+r+(p-1)) (originalResidueGraphAdjacentMixedSlotAt31 S f V a W h) := by
  have hL : V.deg+(p-1+(0-1+W.deg))+r+1=n := by omega
  exact originalResidueGraph_left_before_seam_collapse31 S f V a W hL

theorem originalResidueGraphAdjacentRightCollapseAt_read31
    (f : TermsAt (G) r) (V : Table.Walk (G) (.inl ()) (.inl ()))
    (a : (S.supported.dg.hom (K₀) (K₀)).X p)
    (W : Table.Walk (G) (.inr Y) (.inr (K₀)))
    (h : V.deg+(p-1+W.deg)+r=n) :
    originalResidueGraphAdjacentRightCollapseAt31 S f V a W h =
      twist (V.deg+r+(0-1)) (originalResidueGraphAdjacentMixedSlotAt31 S f V a W h) := by
  have hR : V.deg+(0-1+(p-1+W.deg))+r+1=n := by omega
  exact originalResidueGraph_seam_collapse31 S f V a W hR

#print axioms originalResidueGraphAdjacentLeftCollapseAt_read31
#print axioms originalResidueGraphAdjacentRightCollapseAt_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
