import HigherReconstruction.DiagonalBRTVNativeSizedRightAllTable31
import HigherReconstruction.DiagonalBRTVTableMatchOfActualBoundary31

/-! Package signed Hom homotopies for arbitrary native-sized modules
once, before substituting the original singleton and cone carriers. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.NativeSizedDGRight31
open DiagonalRight DiagonalTower DiagonalNativeSizedRight31 Table
universe u
variable {k : Type u} [Field k] {Q : Source.{u,u+1,u+1} k}
variable {X Y : ModuleR Q}
variable (f : (maps X Y).X 0) (hf : (maps X Y).d 0 f = 0)
variable (g : (maps Y X).X 0) (hg : (maps Y X).d 0 g = 0)
variable (hX : ∃ K : (maps X X).X (-1), (maps X X).d (-1) K =
  times (zero_add (0:ℤ)) g f - one X)
variable (hY : ∃ K : (maps Y Y).X (-1), (maps Y Y).d (-1) K =
  times (zero_add (0:ℤ)) f g - one Y)

def sizedRightMatchOfHomotopies31 : (sizedRightAllTable31 Q).Match X Y :=
  let T := sizedRightAllTable31 Q
  matchOfActualBoundary31 (L:=T) ⟨f,hf⟩ ⟨g,hg⟩
    (by
      obtain ⟨K,hK⟩ := hX
      exact tableBoundaryOfDAt31 (show (-1:ℤ)+1=0 by decide) (maps X X) _ K hK)
    (by
      obtain ⟨H,hH⟩ := hY
      exact tableBoundaryOfDAt31 (show (-1:ℤ)+1=0 by decide) (maps Y Y) _ H hH)

theorem sizedRightMatchOfHomotopies_f31 :
    (sizedRightMatchOfHomotopies31 f hf g hg hX hY).f.val = f := rfl

#print axioms sizedRightMatchOfHomotopies31
#print axioms sizedRightMatchOfHomotopies_f31
end HigherReconstruction.PointRecovery.Morita.NativeSizedDGRight31
end
