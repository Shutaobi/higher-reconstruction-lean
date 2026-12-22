import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamUnit31
import HigherReconstruction.DiagonalWalkRecursion

/-! The first two actual signed face reads at the frozen graph
seam: inserting the canonical mixed unit turns an original
right arrow into the same mixed arrow at the binary face, and
the terminal evaluation is pure-κ by the other unit law.
These identities are not a contracting homotopy. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u v t
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {r q n : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S

private theorem originalResidueGraphSlotProductDegree31
    {T : Type t} {L : Table.{u,v,t} k T} {x y z b c : T} {p q s r n : ℤ}
    (f : TermsAt L r) (V : Table.Walk L y z) (W : Table.Walk L x b)
    (a₀ : (L.hom c y).X p) (b₀ : (L.hom b c).X q) (e : p+q=s)
    (h₀ : V.deg+((p+q)-1+W.deg)+r=n) (h₁ : V.deg+(s-1+W.deg)+r=n) :
    Slot f V W h₀ (L.m rfl a₀ b₀) =
      Slot f V W h₁ (L.m e a₀ b₀) := by
  subst s
  rfl

theorem originalResidueGraph_seam_collapse31 {X Z : S.supported.Obj}
    (f : TermsAt (G) r) (V : Table.Walk (G) (.inl ()) (.inl ()))
    (b : (S.supported.dg.hom X (K₀)).X q) (W : Table.Walk (G) (.inr Z) (.inr X))
    (h : V.deg+(0-1+(q-1+W.deg))+r+1=n) :
    collapse f V (Table.Graph.seam (F) ()).val b W h =
      twist (V.deg+r+(0-1)) (Slot f V W (p:=q) (by omega) b) := by
  have hs := originalResidueGraphSlotProductDegree31 f V W
    (Table.Graph.seam (F) ()).val b (zero_add q)
    (show V.deg+((0+q)-1+W.deg)+r=n by omega)
    (show V.deg+(q-1+W.deg)+r=n by omega)
  have hb := originalResidueGraph_seam_after_source31 S b
  unfold collapse
  exact congrArg (twist (V.deg+r+(0-1))) (hs.trans (slot_congr f V W hb))

theorem originalResidueGraph_seam_final31
    (f : TermsAt (G) r) (V : Table.Walk (G) (.inl ()) (.inl ())) :
    finalFace f V (Table.Graph.seam (F) ()).val
      (show V.deg+(0-1+0)+r+1=V.deg+r by omega) =
        -twist (V.deg+r) (f V rfl) := by
  unfold finalFace
  exact congrArg (fun z : (S.supported.dg.hom (K₀) (K₀)).X (V.deg+r) =>
    -twist (V.deg+r) z) (originalResidueGraph_target_after_seam31 S (f V rfl))

#print axioms originalResidueGraph_seam_collapse31
#print axioms originalResidueGraph_seam_final31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
