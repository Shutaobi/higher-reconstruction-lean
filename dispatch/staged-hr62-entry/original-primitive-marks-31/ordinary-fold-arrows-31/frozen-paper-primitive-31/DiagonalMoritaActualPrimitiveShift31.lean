import HigherReconstruction.DiagonalKSActualShiftWitness31
import HigherReconstruction.DiagonalMoritaConclude

/-! The literal cochain shift and inverse homotopies in the comparison
behind manuscript Prop. 2.5, before passing to the endomorphism zigzag.
No fixed comparison of ordinary i/p is assumed on the equipped route. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
universe u v
variable {k : Type u} [Field k]
variable {A : Type v} [CommRing A] {p : Periodic A}
    {U V W : Probe A p} (φ : k →+* A)
variable {B : Type v} [CommRing B] {q : Periodic B}
    {Y Z K P : Probe B q} (ψ : k →+* B)
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 130000

abbrev ActualPrimitiveShift31 (Y P : Probe B q) : Prop :=
  ∃ (i j : ℤ) (e : i+j=0) (e' : j+i=0) (x : KS.ZMap Y P i) (y : KS.ZMap P Y j),
    (∃ h : (H Y Y).X (-1), (H Y Y).d (-1) h = (KS.zcomp e' y x).val - idP Y) ∧
    (∃ h : (H P P).X (-1), (H P P).d (-1) h = (KS.zcomp e x y).val - idP P)

theorem compare_actualPrimitiveShift31 {E D : Type*} [Fintype E] [Fintype D]
    (r : Retract U V) (h : Zigzag (Endk φ W) (Endk φ U))
    (F : Table.Path (pair φ U V) (pair ψ Y Z))
    (hw : IsLocalRing (H0 (Endk φ W))) (hp : IsLocalRing (H0 (Endk ψ P)))
    (a : KS.Through Z K E) (b : KS.Through K P D) :
    ActualPrimitiveShift31 Y P := by
  obtain ⟨e,⟨YZ⟩⟩ := pass r F
  have z := h.trans e
  obtain ⟨g⟩ := z.viaH0
  haveI lY : IsLocalRing (H0 (endDG Y)) := Corner.via_local (g.trans (KS.localIso ψ Y))
  haveI lP : IsLocalRing (H0 (endDG P)) := Corner.via_local (KS.localIso ψ P)
  exact ((YZ.trans a).trans b).actualShiftWitness31

open DiagonalPowerBoxes
universe d
variable {I : Type d} {t : Periodic (R k I)} {L T K₀ P₀ : Probe (R k I) t}

theorem compare_at_point_actualPrimitiveShift31
    {A₀ : Type (max u d)} [CommRing A₀] {q₀ : Periodic A₀}
    {U₀ V₀ W₀ : Probe A₀ q₀} (φ : k →+* A₀)
    (r : Retract U₀ V₀) (h : Zigzag (Endk φ W₀) (Endk φ U₀))
    (F : Table.Path (pair φ U₀ V₀) (pair (algebraMap k (R k I)) T L))
    (hw : IsLocalRing (H0 (Endk φ W₀)))
    (hp : IsLocalRing (H0 (Endk (algebraMap k (R k I)) P₀)))
    (a : Retracts L K₀) (b : Retracts K₀ P₀) : ActualPrimitiveShift31 T P₀ := by
  obtain ⟨_,_,⟨a⟩⟩ := KS.through_retract a
  obtain ⟨_,_,⟨b⟩⟩ := KS.through_retract b
  exact compare_actualPrimitiveShift31 φ _ r h F hw hp a b

#print axioms compare_actualPrimitiveShift31
#print axioms compare_at_point_actualPrimitiveShift31
end HigherReconstruction.PointRecovery.Morita
end
