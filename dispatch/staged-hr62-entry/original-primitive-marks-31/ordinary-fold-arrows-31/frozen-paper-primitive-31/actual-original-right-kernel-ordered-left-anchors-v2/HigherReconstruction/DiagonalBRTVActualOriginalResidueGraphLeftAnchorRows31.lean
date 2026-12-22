import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftAnchorWord31

/-! Ordered anchor summands on the literal original left word before
the true right remainder. The first summand preserves the current
prefix. The recursive summands move exactly one original left
letter back into that prefix, without changing the right suffix.
These are native cochain values, not yet a chain homotopy. -/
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

def originalResidueGraphLeftAnchorRow31 (f : TermsAt (G) r)
    (V : Table.Walk (LC) () t) (P : Table.Walk (G) (.inl t) (.inl ()))
    (U : Table.Walk S.supported.dg Y (K₀)) (h : P.deg+V.deg+U.deg+(r-1)=n) :
    ((G).hom (.inr Y) (.inl ())).X n :=
  twist (P.deg+r-1) (f (originalResidueGraphLeftAnchorWord31 S V P U) (by
    rw [originalResidueGraphLeftAnchorWord_deg31]
    omega))

theorem originalResidueGraphAdvanceLeftAnchor_grade31
    (a : ((LC).hom s t).X p) (V : Table.Walk (LC) () s)
    (P : Table.Walk (G) (.inl t) (.inl ())) (U : Table.Walk S.supported.dg Y (K₀))
    (h : P.deg+(Table.Walk.cons (p:=p) a V).deg+U.deg+(r-1)=n) :
    (originalResidueGraphAdvanceLeftAnchor31 S P a).deg+V.deg+U.deg+(r-1)=n := by
  rw [originalResidueGraphAdvanceLeftAnchor_deg31]
  rw [deg_cons] at h
  omega

def originalResidueGraphLeftAnchorRows31 (f : TermsAt (G) r)
    (V : Table.Walk (LC) () t) (P : Table.Walk (G) (.inl t) (.inl ()))
    (U : Table.Walk S.supported.dg Y (K₀)) (h : P.deg+V.deg+U.deg+(r-1)=n) :
    List (((G).hom (.inr Y) (.inl ())).X n) :=
  Table.Walk.rec (motive:=fun z v => ∀ P : Table.Walk (G) (.inl z) (.inl ()),
      P.deg+v.deg+U.deg+(r-1)=n → List (((G).hom (.inr Y) (.inl ())).X n))
    (fun P h => [originalResidueGraphLeftAnchorRow31 S f (Table.Walk.nil (L:=(LC)) ()) P U h])
    (fun {_ _ p} a v ih P h =>
      originalResidueGraphLeftAnchorRow31 S f (Table.Walk.cons (p:=p) a v) P U h ::
        ih (originalResidueGraphAdvanceLeftAnchor31 S P a)
          (originalResidueGraphAdvanceLeftAnchor_grade31 S a v P U h))
    V P h

theorem originalResidueGraphLeftAnchorRows_nil31 (f : TermsAt (G) r)
    (P : Table.Walk (G) (.inl ()) (.inl ())) (U : Table.Walk S.supported.dg Y (K₀))
    (h : P.deg+(Table.Walk.nil (L:=(LC)) ()).deg+U.deg+(r-1)=n) :
    originalResidueGraphLeftAnchorRows31 S f (Table.Walk.nil (L:=(LC)) ()) P U h =
      [originalResidueGraphLeftAnchorRow31 S f (Table.Walk.nil (L:=(LC)) ()) P U h] := rfl

theorem originalResidueGraphLeftAnchorRows_cons31 (f : TermsAt (G) r)
    (a : ((LC).hom s t).X p) (V : Table.Walk (LC) () s)
    (P : Table.Walk (G) (.inl t) (.inl ())) (U : Table.Walk S.supported.dg Y (K₀))
    (h : P.deg+(Table.Walk.cons (p:=p) a V).deg+U.deg+(r-1)=n) :
    originalResidueGraphLeftAnchorRows31 S f (Table.Walk.cons (p:=p) a V) P U h =
      originalResidueGraphLeftAnchorRow31 S f (Table.Walk.cons (p:=p) a V) P U h ::
        originalResidueGraphLeftAnchorRows31 S f V (originalResidueGraphAdvanceLeftAnchor31 S P a) U
          (originalResidueGraphAdvanceLeftAnchor_grade31 S a V P U h) := rfl

#print axioms originalResidueGraphLeftAnchorRow31
#print axioms originalResidueGraphAdvanceLeftAnchor_grade31
#print axioms originalResidueGraphLeftAnchorRows_nil31
#print axioms originalResidueGraphLeftAnchorRows_cons31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
