import HigherReconstruction.PeifferReconstruction
import HigherReconstruction.HHCOSWindowFollow

/-!
# The prescribed H⁻¹ map is not lost on passing back to the full dg algebra
The criterion with both labels is stronger than the criterion with H⁰ alone.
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

def fullHminus : LinearMap.ker (balanced W).bd ≃ₗ[k] COS.H (full W) (-1) :=
  (windowHminus W).trans ((full W).windowEquiv (le_refl (-1)) (by decide : (-1:ℤ) ≤ 0)).symm

omit [Nontrivial W.words.fragment.H0] in
theorem fullHminus_natural (m : LinearMap.ker (balanced W).bd) :
    (full W).windowEquiv (le_refl (-1)) (by decide : (-1:ℤ) ≤ 0) (fullHminus W m) =
      windowHminus W m :=
  ((full W).windowEquiv (le_refl (-1)) (by decide : (-1:ℤ) ≤ 0)).apply_symm_apply _

omit [Nontrivial W.words.fragment.H0] in
theorem fullHminus_raw (z : W.cutModel.rawH (-1)) :
    fullHminus W (W.words.fragment.identify (W.hMinusInWords z)) =
      Windows.raw W.cutModel (Windows.signedInternal W) (-1) z := by
  apply ((full W).windowEquiv (le_refl (-1)) (by decide : (-1:ℤ) ≤ 0)).injective
  exact (fullHminus_natural W _).trans (windowHminus_raw W z)

variable (Z : HAdjoin.Data k Γ) [Nontrivial Z.words.fragment.H0]
  (φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0)

def fullBoth (ψ : LinearMap.ker (balanced W).bd → LinearMap.ker (balanced Z).bd) : Prop :=
  ∃ f : COS.Zigzag (full W) (full Z),
    (∀ z, fullH0 Z (f.equiv 0 z) = φ (fullH0 W z)) ∧
      ∀ m, fullHminus Z (ψ m) = f.equiv (-1) (fullHminus W m)

set_option maxHeartbeats 500000 in
omit [Nontrivial W.words.fragment.H0] [Nontrivial Z.words.fragment.H0] in
theorem fullBoth_cut (ψ : LinearMap.ker (balanced W).bd → LinearMap.ker (balanced Z).bd)
    (h : fullBoth W Z φ ψ) : windowBoth W Z φ ψ := by
  obtain ⟨f,h₀,h₁⟩ := h
  refine ⟨f.window (-1),?_,?_⟩
  · intro z
    obtain ⟨x,rfl⟩ := ((full W).windowEquiv (by decide : (-1:ℤ) ≤ 0) le_rfl).surjective z
    rw [f.window_natural,fullH0_natural,fullH0_natural,h₀]
  · intro m
    change windowHminus Z (ψ m) = (f.window (-1)).equiv (-1) (windowHminus W m)
    rw [← fullHminus_natural Z,← fullHminus_natural W,f.window_natural]
    exact congrArg ((full Z).windowEquiv (le_refl (-1)) (by decide : (-1:ℤ) ≤ 0)) (h₁ m)

variable (a₃ : COS.ThreeData (presentation W)) (b₃ : COS.ThreeData (presentation Z))
  (roots : Block.RootCondition k)
  (B : Type u) [CommRing B] [Algebra k B] [Algebra B W.words.fragment.H0]
  [IsScalarTower k B W.words.fragment.H0] [IsNoetherianRing B] [Module.Finite B W.words.fragment.H0]
  [IsLocalRing B] [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
  (residue : Function.Surjective (algebraMap k (B ⧸ IsLocalRing.maximalIdeal B)))
  (cos : COS.HasEnvelope a₃.M a₃.m)


include a₃ b₃ roots residue cos in
theorem fullBoth_iff (ψ : LinearMap.ker (balanced W).bd → LinearMap.ker (balanced Z).bd) :
    fullBoth W Z φ ψ ↔ windowBoth W Z φ ψ := by
  refine ⟨fullBoth_cut W Z φ ψ,?_⟩
  rintro ⟨f,h₀,h₁⟩
  obtain ⟨g,hg,ag⟩ := (tagged W).follows (tagged Z) φ (read:=windowH0 W) (read':=windowH0 Z)
    (fullH0_natural W) (fullH0_natural Z) a₃ b₃ roots B residue cos f h₀
  refine ⟨g,hg,?_⟩
  intro m
  apply ((full Z).windowEquiv (le_refl (-1)) (by decide : (-1:ℤ) ≤ 0)).injective
  rw [fullHminus_natural,← ag,fullHminus_natural]
  exact h₁ m

variable {M N C D : Type u} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  [CommRing C] [CommRing D] [Module C M] [Module D N]
  [SMulCommClass C k M] [SMulCommClass D k N]
  {a : FixedPhi.Actions k C W.words.fragment.H0 M} {b : FixedPhi.Actions k D Z.words.fragment.H0 N}
  {s : (balanced W).Choice} {r : (balanced Z).Choice}
  (p : Coefficients (balanced W) s a) (q : Coefficients (balanced Z) r b)



include a₃ b₃ roots residue cos in
theorem full_fixed (ψ : LinearMap.ker (balanced W).bd → LinearMap.ker (balanced Z).bd) :
    fullBoth W Z φ ψ ↔ ∃ f : FixedPhi.FirstIso (minimal p s) (minimal q r),
      f.h0 = φ ∧ ∀ m, q.e.symm (f.unary.e (p.e m)) = ψ m :=
  (fullBoth_iff W Z φ a₃ b₃ roots B residue cos ψ).trans (window_fixed W Z φ p q ψ)

#print axioms fullHminus_raw
#print axioms fullBoth_iff
#print axioms full_fixed
end Adjoined
end HigherReconstruction.PeifferBar

