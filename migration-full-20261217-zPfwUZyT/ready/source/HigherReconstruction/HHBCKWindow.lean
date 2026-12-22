import HigherReconstruction.HHBCKNativePath
import HigherReconstruction.PeifferNCCRInput

/-! Specialization of the native threefold argument, for the marked
h-adjoined algebra. The finite negative pieces and the actual derived
Ext statements are deliberately kept independent at this level. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive HHBarMap COS NCCR Rebase
universe u
variable {k Λ Γ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Ring Γ] [Algebra k Γ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
  (Z : HAdjoin.Data k Γ) [Nontrivial Z.words.fragment.H0]
  (φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0)
  (a : Transfer (presentation W)) (b : Transfer (presentation Z))
  (fg : ∀ i : ℤ, i < 0 → Module.Finite W.words.fragment.H0 (a.pres.Graded i))
  (fg' : ∀ i : ℤ, i < 0 → Module.Finite Z.words.fragment.H0 (b.pres.Graded i))
  (roots : Block.RootCondition k)
  (B : Type u) [CommRing B] [Algebra k B] [Algebra B W.words.fragment.H0]
  [IsScalarTower k B W.words.fragment.H0] [IsNoetherianRing B] [Module.Finite B W.words.fragment.H0]
  [IsLocalRing B] [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
  (residue : Function.Surjective (algebraMap k (B ⧸ IsLocalRing.maximalIdeal B)))
  (d : Intrinsic.LocalizedAbove (presentation W) 3 ∧ NativeDelta (presentation W) 3)
  (d' : Intrinsic.LocalizedAbove (presentation Z) 3 ∧ NativeDelta (presentation Z) 3)
  (cos : COS.HasEnvelope a.M a.m)

include a b fg fg' roots residue d d' cos in
theorem native_window : fullOver W Z φ ↔ windowOver W Z φ :=
  (full_path_iff W Z φ).trans
    ((native_first φ a.t b.t a.qi b.qi a.m b.m a.coords b.coords fg fg' roots B residue
      d.1 d'.1 d.2 d'.2 cos).trans
      ((tagged W).cut (tagged Z) φ (read:=windowH0 W) (read':=windowH0 Z)
        (fullH0_natural W) (fullH0_natural Z)))

#print axioms native_window
end HigherReconstruction.PeifferBar.Adjoined
end
