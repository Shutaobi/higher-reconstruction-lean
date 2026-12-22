import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamSuffixLengths31

/-! Native word for a chosen seam position in the original residue
graph. The left part remains on the original left leg; the remaining
left letters are sent by the same original singleton embedding and
followed by the unchanged native right suffix. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {Y : S.supported.Obj} {s t : Unit} {p q r n : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S
local notation "LC" => Table.single (S.supported.dg.atLabel (K₀))
local notation "J" => Table.Graph.right (F)
local notation "I" => Table.Graph.left (F)

def originalResidueGraphLeftAnchorWord31
    (V : Table.Walk (LC) () t) (P : Table.Walk (G) (.inl t) (.inl ()))
    (U : Table.Walk S.supported.dg Y (K₀)) : Table.Walk (G) (.inr Y) (.inl ()) :=
  P.append (Table.Walk.cons (p:=0) (Table.Graph.seam (F) t).val
    (((V.map (F)).append U).map (J)))

theorem originalResidueGraphLeftAnchorWord_deg31
    (V : Table.Walk (LC) () t) (P : Table.Walk (G) (.inl t) (.inl ()))
    (U : Table.Walk S.supported.dg Y (K₀)) :
    (originalResidueGraphLeftAnchorWord31 S V P U).deg = P.deg+V.deg+U.deg-1 := by
  unfold originalResidueGraphLeftAnchorWord31
  rw [deg_append,deg_cons,deg_map,deg_append,deg_map]
  omega

theorem originalResidueGraphLeftAnchorWord_mixedEnd31 {B : S.supported.Obj}
    (P : Table.Walk (G) (.inl ()) (.inl ()))
    (b : (S.supported.dg.hom B (K₀)).X q) (U : Table.Walk S.supported.dg Y B) :
    originalResidueGraphLeftAnchorWord31 S (Table.Walk.nil (L:=(LC)) ()) P
      (Table.Walk.cons (p:=q) b U) = originalResidueGraphInsertedRightPrefix31 S P b U := rfl

def originalResidueGraphAdvanceLeftAnchor31
    (P : Table.Walk (G) (.inl t) (.inl ())) (a : ((LC).hom s t).X p) :
    Table.Walk (G) (.inl s) (.inl ()) :=
  P.append (Table.Walk.cons (p:=p) ((I).push s t p a)
    (Table.Walk.nil (L:=(G)) (Sum.inl s)))

theorem originalResidueGraphAdvanceLeftAnchor_deg31
    (P : Table.Walk (G) (.inl t) (.inl ())) (a : ((LC).hom s t).X p) :
    (originalResidueGraphAdvanceLeftAnchor31 S P a).deg = P.deg+(p-1) := by
  unfold originalResidueGraphAdvanceLeftAnchor31
  rw [deg_append,deg_cons,deg_nil,add_zero]

theorem originalResidueGraphLeftAnchorWord_cons_first31
    (a : ((LC).hom s t).X p) (V : Table.Walk (LC) () s)
    (P : Table.Walk (G) (.inl t) (.inl ())) (U : Table.Walk S.supported.dg Y (K₀)) :
    originalResidueGraphLeftAnchorWord31 S (Table.Walk.cons (p:=p) a V) P U =
      P.append (Table.Walk.cons (p:=0) (Table.Graph.seam (F) t).val
        (Table.Walk.cons (p:=p) ((J).push ((F).obj s) ((F).obj t) p ((F).push s t p a))
          (((V.map (F)).append U).map (J)))) := rfl

#print axioms originalResidueGraphLeftAnchorWord_deg31
#print axioms originalResidueGraphLeftAnchorWord_mixedEnd31
#print axioms originalResidueGraphAdvanceLeftAnchor_deg31
#print axioms originalResidueGraphLeftAnchorWord_cons_first31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
