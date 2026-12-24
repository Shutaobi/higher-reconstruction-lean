import HigherReconstruction.D5GeoKernelWindow
import HigherReconstruction.PeifferPresentation

/-! A first-window path on the actual same two h-adjoined algebras
extends to their full path as soon as their own dimension-three inputs
are supplied. This lemma does not mention a coefficient chart, an
ordinary marking, a chosen automorphism, or a second actual model. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.First
open HHPrimitive HHPrimitive.COS PeifferBar PeifferBar.Adjoined IsLocalRing
universe u
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

variable {k Λ Γ T : Type u} [Field k] [Ring Λ] [Ring Γ]
  [Algebra k Λ] [Algebra k Γ]
  (W : HAdjoin.Data k Λ) (Z : HAdjoin.Data k Γ)
  [Nontrivial W.words.fragment.H0] [Nontrivial Z.words.fragment.H0]
  [CommRing T] [Algebra k T] [Algebra T W.words.fragment.H0]
  [IsScalarTower k T W.words.fragment.H0]
  [IsNoetherianRing T] [Module.Finite T W.words.fragment.H0]
  [IsLocalRing T] [IsAdicComplete (maximalIdeal T) T]

theorem noOriginalWindowOfNoFull85
    (a₃ : COS.ThreeData (presentation W))
    (b₃ : COS.ThreeData (presentation Z))
    (base : Block.RootCondition k)
    (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T)))
    (cos : COS.HasEnvelope a₃.M a₃.m)
    (h : IsEmpty (COS.Zigzag (full W) (full Z))) :
    IsEmpty (COS.Zigzag (window W) (window Z)) := by
  refine ⟨?_⟩
  intro z
  let φ := windowInduced W Z z
  have hwin : windowOver W Z φ :=
    ⟨z,fun v => (windowInduced_at W Z z v).symm⟩
  obtain ⟨p,_⟩ := (full_iff_window W Z φ a₃ b₃ base T res cos).mpr hwin
  exact h.false p

#print axioms noOriginalWindowOfNoFull85
end HigherReconstruction.D5Contact.Formal.Geometry.First
end
