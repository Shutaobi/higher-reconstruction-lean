import HigherReconstruction.PeifferFull
import HigherReconstruction.HHCOSHomModel

/-!
# D13 on the full h-adjoined algebra

No DGSide, presentation edge, augmentation or basis is assumed for this algebra.
Its grading and signed differential are those of the h-adjoined algebra itself.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]

open HHPrimitive PeifferLinear PeifferBridge TwoTerm
namespace Adjoined
variable {Λ Γ : Type u} [Ring Λ] [Ring Γ] [Algebra k Λ] [Algebra k Γ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]

def augmentation : COS.Augmentation (full W) W.words.fragment.H0 where
  nonpos := full_nonpositive W
  π := aug W
  lower := fun h => aug_grade W h
  d := aug_d W

def basis : COS.HomBasis (full W) :=
  letI : Nontrivial (full W).T := ⟨⟨0,1,fun e =>
    zero_ne_one ((map_zero (aug W)).symm.trans ((congrArg (aug W) e).trans (map_one _)))⟩⟩
  COS.HomBasis.choose (full W)

abbrev presentation := (basis W).presentation (augmentation W)

def tagged : COS.Tagged (X:=full W) (presentation W) (fullH0 W) :=
  (basis W).tag (augmentation W) (fullH0 W) (fullH0_mk W)

variable (Z : HAdjoin.Data k Γ) [Nontrivial Z.words.fragment.H0]
  (φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0)

def fullOver : Prop :=
  ∃ p : COS.Zigzag (full W) (full Z), ∀ h, fullH0 Z (p.equiv 0 h) = φ (fullH0 W h)

theorem full_path_iff : fullOver W Z φ ↔ COS.Over φ (presentation W) (presentation Z) :=
  ((tagged W).over (tagged Z) φ).symm

variable (a₃ : COS.ThreeData (presentation W)) (b₃ : COS.ThreeData (presentation Z))
  (roots : Block.RootCondition k)
  (B : Type u) [CommRing B] [Algebra k B] [Algebra B W.words.fragment.H0]
  [IsScalarTower k B W.words.fragment.H0] [IsNoetherianRing B] [Module.Finite B W.words.fragment.H0]
  [IsLocalRing B] [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
  (residue : Function.Surjective (algebraMap k (B ⧸ IsLocalRing.maximalIdeal B)))
  (cos : COS.HasEnvelope a₃.M a₃.m)

include a₃ b₃ roots residue cos in
theorem full_iff_window :
    fullOver W Z φ ↔ windowOver W Z φ :=
  (tagged W).three (tagged Z) φ (read:=windowH0 W) (read':=windowH0 Z)
    (fullH0_natural W) (fullH0_natural Z) a₃ b₃ roots B residue cos

#print axioms augmentation
#print axioms tagged
#print axioms full_path_iff
#print axioms full_iff_window
end Adjoined
end HigherReconstruction.PeifferBar

