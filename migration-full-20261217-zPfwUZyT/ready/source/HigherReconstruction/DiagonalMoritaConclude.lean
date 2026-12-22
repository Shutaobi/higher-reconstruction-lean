import HigherReconstruction.DiagonalMoritaSplit
import HigherReconstruction.DiagonalPointLocal
import HigherReconstruction.DiagonalKSRaw
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

variable {A : Type v} [CommRing A] {p : Periodic A}
    {U V W : Probe A p} (φ : k →+* A)
open DiagonalTensor (forget)
variable {B : Type v} [CommRing B] {q : Periodic B}
    {Y Z K P : Probe B q} (ψ : k →+* B)

/-- Lifting an indecomposable summand of a twisted source through an
enhanced equivalence. Z is the image of the whole twist; Y is the image of its
primitive summand. No indecomposability or locality is assumed on the images. -/
theorem compare {E D : Type*} [Fintype E] [Fintype D]
    (r : Retract U V) (h : Zigzag (Endk φ W) (Endk φ U))
    (F : Table.Path (pair φ U V) (pair ψ Y Z))
    (hw : IsLocalRing (H0 (Endk φ W))) (hp : IsLocalRing (H0 (Endk ψ P)))
    (a : KS.Through Z K E) (b : KS.Through K P D) :
    Zigzag (Endk φ W) (Endk ψ P) := by
  obtain ⟨e,⟨YV⟩⟩ := pass r F
  have zig := h.trans e
  obtain ⟨g⟩ := zig.viaH0
  haveI lY : IsLocalRing (H0 (endDG Y)) := Corner.via_local (g.trans (KS.localIso ψ Y))
  haveI lP : IsLocalRing (H0 (endDG P)) := Corner.via_local (KS.localIso ψ P)
  obtain ⟨s⟩ := ((YV.trans a).trans b).comparison ψ
  exact zig.trans (Zigzag.viaComparison s)

open DiagonalPowerBoxes
universe d
variable {I : Type d} {t : Periodic (R k I)} {L T K₀ P₀ : Probe (R k I) t}

theorem compare_at_point
    {A₀ : Type (max u d)} [CommRing A₀] {q₀ : Periodic A₀}
    {U₀ V₀ W₀ : Probe A₀ q₀} (φ : k →+* A₀)
    (r : Retract U₀ V₀) (h : Zigzag (Endk φ W₀) (Endk φ U₀))
    (F : Table.Path (pair φ U₀ V₀) (pair (algebraMap k (R k I)) T L))
    (hw : IsLocalRing (H0 (Endk φ W₀)))
    (hp : IsLocalRing (H0 (Endk (algebraMap k (R k I)) P₀)))
    (a : Retracts L K₀) (b : Retracts K₀ P₀) :
    Zigzag (Endk φ W₀) (Endk (algebraMap k (R k I)) P₀) := by
  obtain ⟨_,_,⟨a⟩⟩ := KS.through_retract a
  obtain ⟨_,_,⟨b⟩⟩ := KS.through_retract b
  exact compare φ _ r h F hw hp a b

#print axioms compare
#print axioms compare_at_point
end HigherReconstruction.PointRecovery.Morita
end
