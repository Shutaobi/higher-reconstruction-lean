import HigherReconstruction.PeifferWindowAdjoin

/-! # Fixed labels on literal first Postnikov windows -/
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
variable (Z : HAdjoin.Data k Γ) [Nontrivial Z.words.fragment.H0]
  (φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0)

def windowOver : Prop :=
  ∃ p : COS.Zigzag (window W) (window Z),
    ∀ h, windowH0 Z (p.equiv 0 h) = φ (windowH0 W h)

def windowBoth (ψ : LinearMap.ker (balanced W).bd → LinearMap.ker (balanced Z).bd) : Prop :=
  ∃ p : COS.Zigzag (window W) (window Z),
    (∀ h, windowH0 Z (p.equiv 0 h) = φ (windowH0 W h)) ∧
      ∀ m, windowHminus Z (ψ m) = p.equiv ((-2:ℤ)+1) (windowHminus W m)

theorem window_path_iff :
    windowOver W Z φ ↔ COS.Over φ (Kernel.algebra (balanced W)) (Kernel.algebra (balanced Z)) :=
  (COS.change_zero (wordsEdge W) (wordsEdge Z)
    (r:=COS.project (Kernel.algebra (balanced W))) (s:=COS.project (Kernel.algebra (balanced Z)))
    (r':=windowH0 W) (s':=windowH0 Z)
    φ AlgEquiv.refl AlgEquiv.refl (wordsEdge_zero W) (wordsEdge_zero Z)).symm

theorem window_both_iff (ψ : LinearMap.ker (balanced W).bd → LinearMap.ker (balanced Z).bd) :
    windowBoth W Z φ ψ ↔ both W Z φ ψ :=
  (COS.change_both (wordsEdge W) (wordsEdge Z)
    (r:=COS.project (Kernel.algebra (balanced W))) (s:=COS.project (Kernel.algebra (balanced Z)))
    (r':=windowH0 W) (s':=windowH0 Z)
    φ AlgEquiv.refl AlgEquiv.refl (wordsEdge_zero W) (wordsEdge_zero Z)
    (i:=(-2:ℤ)+1) (m:=Edges.kernelClass (balanced W)) (n:=Edges.kernelClass (balanced Z))
    (m':=windowHminus W) (n':=windowHminus Z)
    ψ (LinearEquiv.refl _ _) (LinearEquiv.refl _ _) (wordsEdge_odd W) (wordsEdge_odd Z)).symm

#print axioms window_path_iff
#print axioms window_both_iff
end Adjoined
end HigherReconstruction.PeifferBar

