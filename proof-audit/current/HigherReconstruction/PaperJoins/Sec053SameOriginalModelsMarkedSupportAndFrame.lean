import HigherReconstruction.MKOrigin
import HigherReconstruction.DiagonalSelectedTwMarkedSupport
import HigherReconstruction.PeifferContactFrame

/-! Use the actual original module embedding and its residue object twice:
first to restrict the singularity presentation to the Koszul chart, and
then to detect the nonfree locus by the endomorphisms of the same object.
Neither comparison is supplied as a path between two hypersurfaces. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open Characteristic.K.HExt.Polar Periodic IsLocalRing
variable {I k R : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [DecidableEq I] [Fintype I]
  {E : Equation k I R} {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (p : Models E Y Γ) (m : Morse k) (t : p.Normalization m)
  {P : Hoch.Panels.{0,0,1} k}

set_option maxRecDepth 9500 in
set_option maxHeartbeats 2100000 in
def originalSplitFrameAtResidue53 (c : (E.split m).normalized.chart.Presentation P) :
    Cat.SplitFrame P (E.split m) Y (Γ (R ⧸ maximalIdeal R)) :=
  ⟨((p.normalized m t).supported (E.split_nz m)).some,c⟩

set_option maxRecDepth 9500 in
set_option maxHeartbeats 2100000 in
theorem originalMarkedResidueSupport53
    (p : Models E Y Γ) (m : Morse k) (t : p.Normalization m)
    (ρ : Cat.Rep k R Y.O) (s : ρ.StableEnd Y.G) (h : ρ.Takahashi Y.G) :
    ρ.nf (Γ (R ⧸ maximalIdeal R)) = {maximalIdeal R} := by
  let D := E.split m
  let x := p.normalized m t
  let J : Split.Direct.Representatives x.singular := {
    O := Y.O, L := Y.G, z := Y.B
    x := Γ (R ⧸ maximalIdeal R), rep := ρ
    at_point := x.original, sign := x.cones, stable := s, order := h }
  let Z : BRTV.Singularity.FullSource (BRTV.Source.presentation D (E.chart m)) x.singular :=
    ⟨x.orlov,x.coker,x.pv⟩
  exact J.marked_support Z (D.preserves_nonzero (E.split_nz m)) D.normalized.chart.h
    D.normalized.full_splits

#print axioms originalSplitFrameAtResidue53
#print axioms originalMarkedResidueSupport53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end
