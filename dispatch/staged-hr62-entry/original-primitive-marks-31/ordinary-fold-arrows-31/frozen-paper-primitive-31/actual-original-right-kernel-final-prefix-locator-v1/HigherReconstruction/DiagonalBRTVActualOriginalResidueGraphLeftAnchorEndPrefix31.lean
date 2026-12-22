import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftAnchorWord31

/-! The final original prefix after the finite left-anchor recursion.
It is the initial prefix followed by the same pure-left native
word under the original left inclusion. The advance equation
uses one actual left letter, not an isomorphic replacement. -/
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

def originalResidueGraphLeftAnchorEndPrefix31
    (V : Table.Walk (LC) () t) (P : Table.Walk (G) (.inl t) (.inl ())) :
    Table.Walk (G) (.inl ()) (.inl ()) :=
  P.append (V.map (I))

theorem originalResidueGraphLeftAnchorEndPrefix_deg31
    (V : Table.Walk (LC) () t) (P : Table.Walk (G) (.inl t) (.inl ())) :
    (originalResidueGraphLeftAnchorEndPrefix31 S V P).deg=P.deg+V.deg := by
  rw [originalResidueGraphLeftAnchorEndPrefix31,deg_append,deg_map]

theorem originalResidueGraphLeftAnchorEndPrefix_nil31
    (P : Table.Walk (G) (.inl ()) (.inl ())) :
    originalResidueGraphLeftAnchorEndPrefix31 S (Table.Walk.nil (L:=(LC)) ()) P=P := by
  change P.append (Table.Walk.nil (L:=(G)) (Sum.inl ())) = P
  exact Table.Walk.rec (motive:=fun _ w => w.append (Table.Walk.nil (L:=(G)) (Sum.inl ()))=w)
    rfl (fun a _ ih => congrArg (fun v => Table.Walk.cons a v) ih) P

theorem originalResidueGraphLeftAnchorEndPrefix_advance31
    (a : ((LC).hom s t).X p) (V : Table.Walk (LC) () s)
    (P : Table.Walk (G) (.inl t) (.inl ())) :
    originalResidueGraphLeftAnchorEndPrefix31 S V (originalResidueGraphAdvanceLeftAnchor31 S P a) =
      originalResidueGraphLeftAnchorEndPrefix31 S (Table.Walk.cons (p:=p) a V) P := by
  let b : ((G).hom (.inl s) (.inl t)).X p := (I).push s t p a
  let A := Table.Walk.cons (p:=p) b (Table.Walk.nil (L:=(G)) (Sum.inl s))
  let W := V.map (I)
  change (P.append A).append W = P.append (Table.Walk.cons (p:=p) b W)
  exact Table.Walk.rec (motive:=fun _ w =>
      (w.append A).append W = w.append (Table.Walk.cons (p:=p) b W))
    rfl (fun c _ ih => congrArg (fun w => Table.Walk.cons c w) ih) P

#print axioms originalResidueGraphLeftAnchorEndPrefix_deg31
#print axioms originalResidueGraphLeftAnchorEndPrefix_nil31
#print axioms originalResidueGraphLeftAnchorEndPrefix_advance31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
