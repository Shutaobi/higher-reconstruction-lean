import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0RetractionBoundary31

/-! The homotopy idempotent of the actual printed projector: for the
verified retraction primitive b, the new primitive is literally j b r.
The proof uses only the actual Table Leibniz law and unchanged cycles. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {X : Type w} (L : Table.{u,v,w} k X) {P K : X}
set_option maxHeartbeats 1300000

theorem zeroDegreeProjectorBoundary_of_retraction31 (j : L.ZMap P K 0) (r : L.ZMap K P 0)
    (b : (L.hom P P).X (-1))
    (hb : (L.hom P P).d (-1) b = L.m (zero_add (0:ℤ)) r.val j.val - L.id P) :
    (L.hom K K).d (-1)
      (L.m (add_zero (-1:ℤ)) (L.m (zero_add (-1:ℤ)) j.val b) r.val) =
      L.m (zero_add (0:ℤ)) (L.m (zero_add (0:ℤ)) j.val r.val)
        (L.m (zero_add (0:ℤ)) j.val r.val) - L.m (zero_add (0:ℤ)) j.val r.val := by
  let e : (0:ℤ)+0=0 := zero_add 0
  let q := L.m e j.val r.val
  have dL : (L.hom P K).d (-1) (L.m (zero_add (-1:ℤ)) j.val b) =
      L.m e j.val ((L.hom P P).d (-1) b) := by
    have h := L.leibniz (zero_add (-1:ℤ)) j.val b
    rw [show (L.hom P K).d 0 j.val = 0 from j.property, map_zero,
      LinearMap.zero_apply, zero_add] at h
    simpa only [twist, (show (0:ℤ)%2=0 by decide), if_pos] using h
  have dR : (L.hom K K).d (-1)
      (L.m (add_zero (-1:ℤ)) (L.m (zero_add (-1:ℤ)) j.val b) r.val) =
      L.m e ((L.hom P K).d (-1) (L.m (zero_add (-1:ℤ)) j.val b)) r.val := by
    rw [L.leibniz, show (L.hom K P).d 0 r.val = 0 from r.property, map_zero,
      DiagonalEnriched.twist_zero, add_zero]
    rfl
  have hprod : L.m e (L.m e j.val (L.m e r.val j.val)) r.val = L.m e q q := by
    calc
      _ = L.m e j.val (L.m e (L.m e r.val j.val) r.val) := L.assoc e e j.val (L.m e r.val j.val) r.val
      _ = L.m e j.val (L.m e r.val q) := congrArg (L.m e j.val) (L.assoc e e r.val j.val r.val)
      _ = _ := (L.assoc e e j.val r.val q).symm
  have hunit : L.m e (L.m e j.val (L.id P)) r.val = q :=
    congrArg (fun u => L.m e u r.val) (L.unit j.val).2
  calc
    _ = L.m e (L.m e j.val (L.m e r.val j.val - L.id P)) r.val := by rw [dR, dL, hb]
    _ = L.m e (L.m e j.val (L.m e r.val j.val)) r.val -
        L.m e (L.m e j.val (L.id P)) r.val := by
      simp only [map_sub, LinearMap.sub_apply]
    _ = _ := by rw [hprod, hunit]

#print axioms zeroDegreeProjectorBoundary_of_retraction31
end HigherReconstruction.PointRecovery.Morita.Table

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
open BoundedCoh BoundedQuotient SYStalk.StalkBounded
open DiagonalClasses (cls_eq)
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential)
set_option maxHeartbeats 1300000
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 155000

local notation "Lₒ" => (actualSYTable31 k (R:=R))
local notation "Pₒ" => (object (rawFrozenPrintedPartCoh31 e))
local notation "Kₒ" => (object (Coh.residue R))

theorem canonicalPrintedP0RetractionLiteralIdBoundary31 (nz : A.potential ≠ 0) :
    ∃ u : ((Lₒ).hom Pₒ Pₒ).X (-1),
      (((Lₒ).hom Pₒ Pₒ).d (-1)) u =
        ((Lₒ).zcomp (zero_add (0:ℤ)) (canonicalPrintedP0BackCycle31 e nz)
          (canonicalPrintedP0ForwardCycle31 e)).val - (Lₒ).id Pₒ := by
  obtain ⟨u,hu⟩ := canonicalPrintedP0RetractionBoundary31 e nz
  let i := canonicalPrintedP0IdentityCycle31 e
  let o : (Lₒ).ZMap Pₒ Pₒ 0 := ⟨(Lₒ).id Pₒ,(Lₒ).closed Pₒ⟩
  have hi : Table.degreeZero i = Table.degreeZero o := canonicalPrintedP0IdentityCycle31_cls e
  obtain ⟨v,hv⟩ := ((cls_eq i o).trans
    (DiagonalEnriched.boundary_at (D:=(Lₒ).hom Pₒ Pₒ) (n:=(-1:ℤ)) (i.val-o.val))).mp hi
  refine ⟨u+v,?_⟩
  rw [map_add, hu, hv]
  change _ - i.val + (i.val - (Lₒ).id Pₒ) = _
  abel

def canonicalPrintedResidueProjectorCycle31 (nz : A.potential ≠ 0) : (Lₒ).ZMap Kₒ Kₒ 0 :=
  (Lₒ).zcomp (zero_add (0:ℤ)) (canonicalPrintedP0ForwardCycle31 e) (canonicalPrintedP0BackCycle31 e nz)

theorem canonicalPrintedResidueProjectorCycle_cls31 (nz : A.potential ≠ 0) :
    Table.degreeZero (canonicalPrintedResidueProjectorCycle31 e nz) =
      canonicalPrintedResidueToP031 e nz ≫ canonicalPrintedP0IntoResidue31 e nz :=
  (((Lₒ).comp_cls (zero_add (0:ℤ)) (canonicalPrintedP0ForwardCycle31 e)
    (canonicalPrintedP0BackCycle31 e nz)).symm.trans
    (congrArg₂ (fun u v => (Lₒ).comp (zero_add (0:ℤ)) u v)
      (canonicalPrintedP0ForwardCycle31_cls e nz) (canonicalPrintedP0BackCycle31_cls e nz)))

theorem canonicalPrintedResidueProjectorBoundary31 (nz : A.potential ≠ 0) :
    ∃ b : ((Lₒ).hom Kₒ Kₒ).X (-1),
      (((Lₒ).hom Kₒ Kₒ).d (-1)) b =
        (Lₒ).m (zero_add (0:ℤ)) (canonicalPrintedResidueProjectorCycle31 e nz).val
          (canonicalPrintedResidueProjectorCycle31 e nz).val -
          (canonicalPrintedResidueProjectorCycle31 e nz).val := by
  obtain ⟨b,hb⟩ := canonicalPrintedP0RetractionLiteralIdBoundary31 e nz
  let j := canonicalPrintedP0ForwardCycle31 e
  let r := canonicalPrintedP0BackCycle31 e nz
  refine ⟨(Lₒ).m (add_zero (-1:ℤ)) ((Lₒ).m (zero_add (-1:ℤ)) j.val b) r.val,?_⟩
  exact (Lₒ).zeroDegreeProjectorBoundary_of_retraction31 j r b hb

#print axioms canonicalPrintedP0RetractionLiteralIdBoundary31
#print axioms canonicalPrintedResidueProjectorCycle_cls31
#print axioms canonicalPrintedResidueProjectorBoundary31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
