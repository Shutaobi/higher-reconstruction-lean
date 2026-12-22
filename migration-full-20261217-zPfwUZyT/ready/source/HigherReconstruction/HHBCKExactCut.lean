import HigherReconstruction.HHBCKNativeLabels
import HigherReconstruction.HHBCKAbove
import HigherReconstruction.HHCOSPathDetermination

import HigherReconstruction.HHCOSCutSpan

/-! §4 and §5.3. Lift the *given* first arrow before asking for a
strict dg realization. No envelope is required for the first two
claims; it enters only when constructing a span. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open scoped TensorProduct
open DGSide Rebase

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q] (φ : R ≃ₐ[k] S)
  {M : Model k A R} {N : Model k B S} {U : Model k J S}

variable {Q₁ J₁ : Type u} [Ring Q₁] [Algebra k Q₁] {U₁ : Model k J₁ R}
  {P₁ : DGSide U₁ Q₁} {P₂ : DGSide U Q}
  (t : Transition M U₁) (s : Transition N U)
  (qi : Function.Bijective (Unary.onH (M.d₁_unary U₁ t.amap)))
  (qi' : Function.Bijective (Unary.onH (N.d₁_unary U s.amap)))
  (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0)
  (d : ℤ) (hd : 2 ≤ d)
  (coords : Function.Bijective M.zeroCoordinates)
  (coords' : Function.Bijective N.zeroCoordinates)
  (fg : ∀ i : ℤ, i < 0 → Module.Finite R
    ((HHSemi.presents_minimal P₁ t (Cut.minUnary m) qi coords).Graded i))
  (fg' : ∀ i : ℤ, i < 0 → Module.Finite S
    ((HHSemi.presents_minimal P₂ s (Cut.minUnary n) qi' coords').Graded i))
  (above : Intrinsic.LocalizedAbove P₁ d) (above' : Intrinsic.LocalizedAbove P₂ d)
  (roots : Block.RootCondition k)
  (Z : Type u) [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] [IsLocalRing Z]
  [IsAdicComplete (IsLocalRing.maximalIdeal Z) Z]
  (residue : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z)))
  (p : Zigzag (truncated P₁ (2-d)) (truncated P₂ (2-d)))

set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

include qi qi' m n d hd coords coords' fg fg' roots above above' residue in
theorem native_cut_extension
    (a : Arrow (Cut.model M m (suspendedCutoff d hd)) (Cut.model N n (suspendedCutoff d hd)))
    (z : a.f [] = 0) (iso : Function.Bijective (unary a.f))
    (mark : Realizes φ (Cut.model M m (suspendedCutoff d hd))
      (Cut.model N n (suspendedCutoff d hd)) a.f) :
    Extension φ m n (suspendedCutoff d hd) a ↔ NativeMatches φ P₁ P₂ d := by
  refine Iff.trans ?_ (nativeMatches_iff φ P₁ P₂ d).symm
  rw [← stagePhi_unique φ m n (suspendedCutoff d hd) coords coords' a iso mark]
  exact (postnikov t s qi qi' m n d hd coords coords' fg fg'
    ((Intrinsic.localizedAbove_iff P₁ d).mp above)
    ((Intrinsic.localizedAbove_iff P₂ d).mp above') roots Z residue a z iso).1

include qi qi' m n d hd coords coords' fg fg' roots above above' residue in
theorem native_exact_cut (read : Reads φ (dgCutoff d hd) p)
    (mat : NativeMatches φ P₁ P₂ d) :
    (∃ f, Represents t s qi qi' m n d hd p f) ∧
    (∀ f, Represents t s qi qi' m n d hd p f →
      Extension φ m n (suspendedCutoff d hd) f) := by
  refine ⟨representative t s qi qi' m n d hd p,?_⟩
  intro f hf
  have mark := (representative_label φ t s qi qi' m n d hd coords coords' p f hf).mp read
  exact (native_cut_extension φ t s qi qi' m n d hd coords coords' fg fg'
    above above' roots Z residue f hf.1 hf.2.1 mark).mpr mat

include qi qi' m n d hd coords coords' fg fg' roots above above' residue in
theorem native_cut_follows (read : Reads φ (dgCutoff d hd) p)
    (mat : NativeMatches φ P₁ P₂ d) (cos : HasEnvelope M m) :
    Follows φ d p := by
  obtain ⟨⟨f,h⟩,each⟩ := native_exact_cut φ t s qi qi' m n d hd coords coords' fg fg'
    above above' roots Z residue p read mat
  exact strictify_cut φ t s qi qi' m n d hd coords coords' p f cos h (each f h)

#print axioms native_cut_extension
#print axioms native_exact_cut
#print axioms native_cut_follows
end HigherReconstruction.HHPrimitive.COS
end
