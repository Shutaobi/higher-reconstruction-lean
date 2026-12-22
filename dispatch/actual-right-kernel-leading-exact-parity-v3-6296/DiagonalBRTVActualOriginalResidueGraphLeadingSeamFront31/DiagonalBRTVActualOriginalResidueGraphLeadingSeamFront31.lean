import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamSourceUnit31
import HigherReconstruction.DiagonalWalkRecursion

/-! Leading face at the initial original seam. Its exact external
normalizing sign changes the native same-right coefficient to
its negative. The output grade is that of the untouched tail
plus the cochain degree. -/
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
local notation "D" => S.supported.dg

def originalResidueGraphLeadingSeamFront31 (f : TermsAt (G) r)
    (W : Table.Walk (G) (.inr Y) (.inr (K₀))) :
    ((G).hom (.inr Y) (.inl ())).X (W.deg+r) :=
  Table.Walk.front (L:=(G)) (n:=W.deg+r) f
    (Table.Walk.cons (p:=0) (Table.Graph.seam (F) ()).val W)
    (by rw [deg_cons]; omega)

theorem originalResidueGraphLeadingSeamFront_read31 (f : TermsAt (G) r)
    (W : Table.Walk (G) (.inr Y) (.inr (K₀))) :
    originalResidueGraphLeadingSeamFront31 S f W =
      twist (r*(0-1)) (show ((G).hom (.inr Y) (.inl ())).X (W.deg+r) from f (x:=.inr Y) (y:=.inr (K₀)) (n:=W.deg+r) W rfl) := by
  have h : 0-1+W.deg+r+1=W.deg+r := by omega
  have hu := originalResidueGraph_seam_after_source31 S (X:=Y) (q:=W.deg+r)
    (show ((D).hom Y (K₀)).X (W.deg+r) from f (x:=.inr Y) (y:=.inr (K₀)) (n:=W.deg+r) W rfl)
  exact (Table.Walk.front_cons (L:=(G)) (n:=W.deg+r) f (Table.Graph.seam (F) ()).val W h).trans
    (congrArg (twist (r*(0-1))) hu)

theorem originalResidueGraphLeadingSeamFront_normalized31 (f : TermsAt (G) r)
    (W : Table.Walk (G) (.inr Y) (.inr (K₀))) :
    twist (r-1) (originalResidueGraphLeadingSeamFront31 S f W) =
      -(show ((G).hom (.inr Y) (.inl ())).X (W.deg+r) from f (x:=.inr Y) (y:=.inr (K₀)) (n:=W.deg+r) W rfl) := by
  have er : r*(0-1)=-r := by ring
  rw [originalResidueGraphLeadingSeamFront_read31,er]
  by_cases hr : r%2=0
  · have h₁ : (r-1)%2≠0 := by omega
    have h₂ : (-r)%2=0 := by omega
    simp only [twist,if_neg h₁,if_pos h₂]
  · have h₁ : (r-1)%2=0 := by omega
    have h₂ : (-r)%2≠0 := by omega
    simp only [twist,if_pos h₁,if_neg h₂]

#print axioms originalResidueGraphLeadingSeamFront_read31
#print axioms originalResidueGraphLeadingSeamFront_normalized31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
