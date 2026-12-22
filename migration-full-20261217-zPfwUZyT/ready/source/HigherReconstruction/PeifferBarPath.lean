import HigherReconstruction.PeifferBarLayers
import HigherReconstruction.HHCOSOver

/-! # The criterion reads the given zigzag's odd map -/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]


open HigherReconstruction.HHPrimitive
open TwoTerm
open HigherReconstruction.HHPrimitive.Rebase
namespace Fixed
variable {A B M N C D : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  [CommRing C] [CommRing D] [Module C M] [Module D N]
  [SMulCommClass C k M] [SMulCommClass D k N]
  {a : FixedPhi.Actions k C A M} {b : FixedPhi.Actions k D B N}
  {x : a.cycles} {y : b.cycles}
  {P : Chart k A M} {Q : Chart k B N} {φ : A ≃ₐ[k] B}
  {L L' : Type u} [Ring L] [Ring L'] [Algebra k L] [Algebra k L']
  {U : Model k I A} {V : Model k J B}
  {D₁ : DGSide U L} {D₂ : DGSide V L'}
  (s : Transition (source P a x) U) (t : Transition (source Q b y) V)
  (qi : Function.Bijective (Unary.onH ((source P a x).d₁_unary U s.amap)))
  (qi' : Function.Bijective (Unary.onH ((source Q b y).d₁_unary V t.amap)))

include qi qi' in
theorem along (p : COS.Zigzag (COS.side D₁) (COS.side D₂))
    (over : ∀ h, COS.project D₂ (p.equiv 0 h) = φ (COS.project D₁ h)) :
    ∃ f : FixedPhi.FirstIso x y, f.h0 = φ ∧ ∀ m,
      oddClass D₂ t (f.unary.e m) = p.equiv ((-2:ℤ)+1) (oddClass D₁ s m) := by
  obtain ⟨e,h⟩ := COS.collapse_over s t (isMinimal P a x) (isMinimal Q b y) qi qi' p over
  exact ⟨ofIso e,rfl,odd_effect s t e p h⟩

include qi qi' in
theorem realize_first (cos : COS.HasEnvelope (source P a x) (isMinimal P a x))
    (f : FixedPhi.FirstIso x y) :
    ∃ X : COS.Span f.h0 D₁ D₂, ∀ m, oddClass D₂ t (f.unary.e m) =
      X.zigzag.equiv ((-2:ℤ)+1) (oddClass D₁ s m) := by
  obtain ⟨i,hi⟩ := lift_first P Q f
  obtain ⟨X,h⟩ := strict_span (D₁:=D₁) (D₂:=D₂) s t qi qi' cos i
  rw [of_lift f i hi] at h
  exact ⟨X,h⟩

include qi qi' in
theorem by_odd_map (cos : COS.HasEnvelope (source P a x) (isMinimal P a x))
    (ψ : M → N) :
    (∃ p : COS.Zigzag (COS.side D₁) (COS.side D₂),
      (∀ h, COS.project D₂ (p.equiv 0 h) = φ (COS.project D₁ h)) ∧
      ∀ m, oddClass D₂ t (ψ m) = p.equiv ((-2:ℤ)+1) (oddClass D₁ s m)) ↔
    ∃ f : FixedPhi.FirstIso x y, f.h0 = φ ∧ ∀ m, f.unary.e m = ψ m := by
  constructor
  · rintro ⟨p,over,label⟩
    obtain ⟨f,h,g⟩ := along s t qi qi' p over
    exact ⟨f,h,fun m => (odd_class_bij t qi' D₂).1 ((g m).trans (label m).symm)⟩
  · rintro ⟨f,rfl,h⟩
    obtain ⟨X,hX⟩ := realize_first (D₁:=D₁) (D₂:=D₂) s t qi qi' cos f
    exact ⟨X.zigzag,X.zigzag_commutes,fun m => by rw [← h m]; exact hX m⟩

include qi qi' in
theorem cyclic_iff [Finite (MaximalSpectrum D)]
    (cs : COS.HasEnvelope (source P a x) (isMinimal P a x))
    (h : FixedPhi.EndScalars b) (c : FixedPhi.Change a b φ) :
    COS.Over φ D₁ D₂ ↔
      c.transportEquiv '' FixedPhi.cyclic C (a.kappa x) = FixedPhi.cyclic D (b.kappa y) :=
  (COS.over_iff s t (isMinimal P a x) (isMinimal Q b y) qi qi'
    (coordinates P x) (coordinates Q y) cs).trans (fixed_criterion P Q h c x y)

#print axioms along
#print axioms realize_first
#print axioms by_odd_map
#print axioms cyclic_iff
end Fixed
end HigherReconstruction.PeifferBar

