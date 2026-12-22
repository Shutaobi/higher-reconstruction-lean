import HigherReconstruction.DiagonalBRTVFoldEntryCokerNaturality31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31
import HigherReconstruction.DiagonalBRTVInputs

/-! Canonical coker chart-change components in the original S.
The actual linear equivalence already used by Orlov.by_entry induces
the specified H⁰ isomorphism and its morphism-level natural square. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory
open FormalDiagonalHessian DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
open PointRecovery PointRecovery.Morita Characteristic.Upper
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (S : Singularity k R) (s : Fibre k R F)
variable {X Y : Probe (P k I) (curvature F)}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev originalFoldCokerObj31 (X : Probe (P k I) (curvature F)) :
    Table.OriginalHZeroObj31 S.model.dg := ⟨S.coh.atModule (s.cokernel X)⟩

abbrev originalEntryCokerObj31 (X : Probe (P k I) (curvature F)) :
    Table.OriginalHZeroObj31 S.model.dg := ⟨S.coh.atModule (s.entryCok (Z2.fold X))⟩

/-- Not an arbitrary endpoint match: both components are the images of
the actual coordinate equivalence used in Orlov.by_entry. -/
def originalFoldEntryIso31 (X : Probe (P k I) (curvature F)) :
    originalFoldCokerObj31 S s X ≅ originalEntryCokerObj31 S s X where
  hom := S.coh.fromMap (M:=s.cokernel X) (N:=s.entryCok (Z2.fold X)) (s.isoCok X).toLinearMap
  inv := S.coh.fromMap (M:=s.entryCok (Z2.fold X)) (N:=s.cokernel X) (s.isoCok X).symm.toLinearMap
  hom_inv_id := by
    change S.model.dg.comp (zero_add (0:ℤ))
      (S.coh.fromMap (M:=s.entryCok (Z2.fold X)) (N:=s.cokernel X) (s.isoCok X).symm.toLinearMap)
      (S.coh.fromMap (M:=s.cokernel X) (N:=s.entryCok (Z2.fold X)) (s.isoCok X).toLinearMap) = _
    rw [← S.coh.mul (M:=s.cokernel X) (N:=s.entryCok (Z2.fold X)) (T:=s.cokernel X),
      show (s.isoCok X).symm.toLinearMap.comp (s.isoCok X).toLinearMap = LinearMap.id from
        LinearMap.ext (s.isoCok X).symm_apply_apply, S.coh.one]
  inv_hom_id := by
    change S.model.dg.comp (zero_add (0:ℤ))
      (S.coh.fromMap (M:=s.cokernel X) (N:=s.entryCok (Z2.fold X)) (s.isoCok X).toLinearMap)
      (S.coh.fromMap (M:=s.entryCok (Z2.fold X)) (N:=s.cokernel X) (s.isoCok X).symm.toLinearMap) = _
    rw [← S.coh.mul (M:=s.entryCok (Z2.fold X)) (N:=s.cokernel X) (T:=s.entryCok (Z2.fold X)),
      show (s.isoCok X).toLinearMap.comp (s.isoCok X).symm.toLinearMap = LinearMap.id from
        LinearMap.ext (s.isoCok X).apply_symm_apply, S.coh.one]
 

abbrev originalFoldCokerArrow31 (f : Ar X Y 0) (hf : (H X Y).d 0 f = 0) :
    originalFoldCokerObj31 S s X ⟶ originalFoldCokerObj31 S s Y :=
  S.coh.fromMap (M:=s.cokernel X) (N:=s.cokernel Y) (s.foldClosedCokerMap31 f hf)

abbrev originalEntryCokerArrow31 (f : Ar X Y 0) (hf : (H X Y).d 0 f = 0) :
    originalEntryCokerObj31 S s X ⟶ originalEntryCokerObj31 S s Y :=
  S.coh.fromMap (M:=s.entryCok (Z2.fold X)) (N:=s.entryCok (Z2.fold Y))
    (s.onLiteralClosedCoker31 (foldEntryClosed31 f hf))

theorem originalFoldEntryIso_natural31 (f : Ar X Y 0) (hf : (H X Y).d 0 f = 0) :
    originalFoldCokerArrow31 S s f hf ≫ (originalFoldEntryIso31 S s Y).hom =
      (originalFoldEntryIso31 S s X).hom ≫ originalEntryCokerArrow31 S s f hf :=
  (S.coh.mul (M:=s.cokernel X) (N:=s.cokernel Y) (T:=s.entryCok (Z2.fold Y))
    (s.foldClosedCokerMap31 f hf) (s.isoCok Y).toLinearMap).symm.trans
    ((congrArg (S.coh.fromMap (M:=s.cokernel X) (N:=s.entryCok (Z2.fold Y)))
      (s.foldEntryCoker_naturality31 f hf)).trans
      (S.coh.mul (M:=s.cokernel X) (N:=s.entryCok (Z2.fold X)) (T:=s.entryCok (Z2.fold Y))
        (s.isoCok X).toLinearMap (s.onLiteralClosedCoker31 (foldEntryClosed31 f hf))))

theorem originalFoldEntryIso_natural_inv31 (f : Ar X Y 0) (hf : (H X Y).d 0 f = 0) :
    originalEntryCokerArrow31 S s f hf ≫ (originalFoldEntryIso31 S s Y).inv =
      (originalFoldEntryIso31 S s X).inv ≫ originalFoldCokerArrow31 S s f hf := by
  let ex := originalFoldEntryIso31 S s X
  let ey := originalFoldEntryIso31 S s Y
  let a := originalFoldCokerArrow31 S s f hf
  let b := originalEntryCokerArrow31 S s f hf
  have h : a ≫ ey.hom = ex.hom ≫ b := originalFoldEntryIso_natural31 S s f hf
  change b ≫ ey.inv = ex.inv ≫ a
  calc
    b ≫ ey.inv = ((ex.inv ≫ ex.hom) ≫ b) ≫ ey.inv := by rw [ex.inv_hom_id, Category.id_comp]
    _ = ex.inv ≫ ((ex.hom ≫ b) ≫ ey.inv) := by simp only [Category.assoc]
    _ = ex.inv ≫ ((a ≫ ey.hom) ≫ ey.inv) := by rw [h]
    _ = ex.inv ≫ a := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Use the same two entry-side components of a genuine comparison
`G`, supplied with its literal arrow readback. The exact Fold-side
components are their composites with the fixed inverse coordinate map.
No entry-side comparison is fabricated here. -/
theorem originalFold_eta_from_entry31 (f : Ar X Y 0) (hf : (H X Y).d 0 f = 0)
    {GX GY : Table.OriginalHZeroObj31 S.model.dg}
    (ηX : GX ≅ originalEntryCokerObj31 S s X) (ηY : GY ≅ originalEntryCokerObj31 S s Y)
    (g : GX ⟶ GY)
    (h : g ≫ ηY.hom = ηX.hom ≫ originalEntryCokerArrow31 S s f hf) :
    g ≫ (ηY.trans (originalFoldEntryIso31 S s Y).symm).hom =
      (ηX.trans (originalFoldEntryIso31 S s X).symm).hom ≫ originalFoldCokerArrow31 S s f hf := by
  let ix := (originalFoldEntryIso31 S s X).inv
  let iy := (originalFoldEntryIso31 S s Y).inv
  let a := originalFoldCokerArrow31 S s f hf
  let b := originalEntryCokerArrow31 S s f hf
  have hb : b ≫ iy = ix ≫ a := originalFoldEntryIso_natural_inv31 S s f hf
  change g ≫ (ηY.hom ≫ iy) = (ηX.hom ≫ ix) ≫ a
  calc
    g ≫ (ηY.hom ≫ iy) = (g ≫ ηY.hom) ≫ iy := (Category.assoc _ _ _).symm
    _ = (ηX.hom ≫ b) ≫ iy := congrArg (fun t => t ≫ iy) h
    _ = ηX.hom ≫ (b ≫ iy) := Category.assoc _ _ _
    _ = (ηX.hom ≫ ix) ≫ a := by rw [hb,Category.assoc]

#print axioms originalFoldEntryIso31
#print axioms originalFoldEntryIso_natural31
#print axioms originalFoldEntryIso_natural_inv31
#print axioms originalFold_eta_from_entry31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
