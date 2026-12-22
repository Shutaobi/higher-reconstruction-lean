import HigherReconstruction.PeifferBarBijection
import HigherReconstruction.HHCOSSpanClasses

/-!
# Both cohomological labels for two-term presentations

The odd isomorphism is visible on *the path's actual H⁻¹ map*, not an
independent choice of an abstract coefficient equivalence.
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

theorem coordinates (P : Chart k A M) (x : a.cycles) :
    Function.Bijective (source P a x).zeroCoordinates := by
  have hz (u : (source P a x).zeroLetters) : (P.ev u.val).2 = 0 := by
    apply P.pureEven
    intro i hi
    have h : P.g i = -1 := ((source P a x).mem_zeroLetters _).mp u.property i hi
    omega
  constructor
  · intro u v eq
    exact Subtype.ext (P.ev.injective (Prod.ext eq ((hz u).trans (hz v).symm)))
  · intro z
    have h : P.ev.symm (z,0) ∈ (source P a x).zeroLetters :=
      ((source P a x).mem_zeroLetters _).mpr (P.weight (by simp [InDegree]))
    refine ⟨⟨_,h⟩,?_⟩
    change (P.ev (P.ev.symm (z,0))).1 = z
    rw [LinearEquiv.apply_symm_apply]

def oddTop (P : Chart k A M) : M →ₗ[k] Top k P.g (-2) :=
  (P.ev.symm.toLinearMap.comp (LinearMap.inr k A M)).codRestrict _ fun m =>
    (Finsupp.mem_supported k (P.ev.symm (0,m))).mpr (P.weight (by simp [InDegree]))

theorem odd_top_bij (P : Chart k A M) : Function.Bijective (oddTop P) := by
  constructor
  · intro u v h
    exact congrArg Prod.snd (P.ev.symm.injective (congrArg Subtype.val h))
  · intro z
    refine ⟨(P.ev z.val).2,Subtype.ext ?_⟩
    change P.ev.symm (0,(P.ev z.val).2) = z.val
    have hz : (P.ev z.val).1 = 0 := by
      apply P.pureOdd
      intro i hi
      have h : P.g i = -2 := out_weight z hi
      omega
    rw [← hz,Prod.mk.eta,LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 900000 in
def oddClass (D₁ : DGSide U L) (s : Transition (source P a x) U) :
    M →ₗ[k] DGSide.At.H D₁.weight D₁.dQ ((-2:ℤ)+1) :=
  (COS.classes (COS.taylor D₁ s) (isMinimal P a x) (-2)).comp (oddTop P)

include qi in
theorem odd_class_bij (D₁ : DGSide U L) : Function.Bijective (oddClass D₁ s) :=
  (COS.classes_bijective D₁ s (isMinimal P a x) qi (-2)).comp (odd_top_bij P)

theorem on_odd (e : Iso φ (source P a x) (source Q b y)) (m : M) :
    topUnary (-2) e.gr (oddTop P m) = oddTop Q ((ofIso e).unary.e m) := by
  apply Subtype.ext
  apply Q.ev.injective
  change Decode.first P Q e.f (0,m) = Q.ev (Q.ev.symm (0,(ofIso e).unary.e m))
  rw [first_pair,LinearEquiv.apply_symm_apply,map_zero]
  rfl

theorem odd_effect (e : Iso φ (source P a x) (source Q b y))
    (p : COS.Zigzag (COS.side D₁) (COS.side D₂))
    (h : ∀ q (z : Top k (source P a x).g q),
      COS.classes (COS.taylor D₂ t) (isMinimal Q b y) q (topUnary q e.gr z) =
        p.equiv (q+1) (COS.classes (COS.taylor D₁ s) (isMinimal P a x) q z)) (m : M) :
    oddClass D₂ t ((ofIso e).unary.e m) = p.equiv ((-2:ℤ)+1) (oddClass D₁ s m) := by
  have H := h (-2) (oddTop P m)
  rw [on_odd e] at H
  exact H

include qi qi' in
theorem strict_span
    (cos : COS.HasEnvelope (source P a x) (isMinimal P a x))
    (e : Iso φ (source P a x) (source Q b y)) :
    ∃ X : COS.Span φ D₁ D₂, ∀ m, oddClass D₂ t ((ofIso e).unary.e m) =
      X.zigzag.equiv ((-2:ℤ)+1) (oddClass D₁ s m) := by
  obtain ⟨X,h⟩ := COS.strictify_classes (P:=D₁) (P':=D₂) s t (isMinimal P a x)
    (isMinimal Q b y) qi qi' (coordinates P x) (coordinates Q y) cos e
  exact ⟨X,odd_effect s t e X.zigzag h⟩

#print axioms coordinates
#print axioms odd_class_bij
#print axioms odd_effect
#print axioms strict_span
end Fixed
end HigherReconstruction.PeifferBar

