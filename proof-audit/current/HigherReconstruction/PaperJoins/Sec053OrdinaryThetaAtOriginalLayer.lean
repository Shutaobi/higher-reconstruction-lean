import HigherReconstruction.PaperJoins.Sec053UnreducedThetaDenominatorAndDual

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open FiniteQuotient FiniteQuotient.Standard D5Contact.Formal.Geometry
open Fibre Fibre.Frame ResidueDual IsLocalRing
open CechSupport CechSupport.Lift.OriginalReductionPC
universe u

namespace CechSupport.Lift.OriginalReductionPC

/-- This inverse is an identity of the ordinary cochain maps, before
passing to cycles and boundaries; it uses the specified algebra map itself. -/
theorem originalOrdinaryIntrinsicUndo53 {k A B D E : Type u} [Field k] [Ring A] [Ring B]
    [Ring D] [Ring E] [Algebra k A] [Algebra k B] [Algebra k D] [Algebra k E]
    [Algebra (O k) D] [Algebra (O k) E] [IsScalarTower k (O k) D] [IsScalarTower k (O k) E]
    [IsLocalRing (O k)] (F : Parameter k A D) (G : Parameter k B E) (θ : A ≃ₐ[k] B)
    (f : List A → Omega k D) :
    FixedPhi.Ordinary.push (G.intrinsic F θ.symm).change
      (FixedPhi.Ordinary.push (F.intrinsic G θ).change f) = f := by
  have h : θ.trans θ.symm = AlgEquiv.refl := by
    ext x
    exact θ.symm_apply_apply x
  calc
    _ = FixedPhi.Ordinary.push (F.intrinsic F (θ.trans θ.symm)).change f :=
      (F.phiSharp_trans G F θ θ.symm f).symm
    _ = FixedPhi.Ordinary.push (F.intrinsic F AlgEquiv.refl).change f :=
      congrArg (fun e : A ≃ₐ[k] A => FixedPhi.Ordinary.push (F.intrinsic F e).change f) h
    _ = _ := F.phiSharp_id f

variable {k R S M N : Type u} [Field k]
    [CommRing R] [Algebra k R] [IsLocalRing R] [AddCommGroup M]
    [Module R M] [Module k M] [IsScalarTower k R M]
    [CommRing S] [Algebra k S] [IsLocalRing S] [AddCommGroup N]
    [Module S N] [Module k N] [IsScalarTower k S N]
    {D E : Type u} [Ring D] [Algebra k D] [Algebra (O k) D] [IsScalarTower k (O k) D]
    [Ring E] [Algebra k E] [Algebra (O k) E] [IsScalarTower k (O k) E]
    [IsLocalRing (O k)]
    (F : Parameter k (Stable R M) D) (G : Parameter k (Stable S N) E)
    (θ : Stable R M ≃ₐ[k] Stable S N)
    (l : Lift (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M) F)
    (r : Lift (AlgEquiv.refl : Stable S N ≃ₐ[k] Stable S N) G)

/-- Genuine original fraction: the same cochain rule already commutes with the
actual forward localization on every test [x/t^n]. No native Order or HH quotient. -/
theorem originalOrdinaryPushAtClearedLayer53 (m : ℕ) (c : Subring.center (Stable S N))
    (hc : (algebraMap S (Stable S N) r.t)^m =
      θ (algebraMap R (Stable R M) l.t) * (c : Stable S N))
    (f : List (Stable R M) → Omega k D) (w : List (Stable S N)) (n : ℕ) (x : Stable R M) :
    omegaOnUnreducedCech51 AlgEquiv.refl G r
      (FixedPhi.Ordinary.push (F.intrinsic G θ).change f w)
      (Loc.layer r.t (Stable S N) (m*n) ((c : Stable S N)^n * θ x)) =
    omegaOnUnreducedCech51 AlgEquiv.refl F l (f (w.map θ.symm))
      (Loc.layer l.t (Stable R M) n x) := by
  let b := f (w.map θ.symm)
  let z := Loc.layer l.t (Stable R M) n x
  let V := (F.intrinsic G θ).dual b
  have hb : FixedPhi.Ordinary.push (F.intrinsic G θ).change f w = V := rfl
  have hl := originalUnreducedTheta_layer53 F G θ l r m c hc n x
  have hv := originalUnreducedTheta_dual53 F G θ l r b z
  calc
    _ = omegaOnUnreducedCech51 AlgEquiv.refl G r V
        (Loc.layer r.t (Stable S N) (m*n) ((c : Stable S N)^n * θ x)) :=
      congrArg (fun o : Omega k E => omegaOnUnreducedCech51 AlgEquiv.refl G r o
        (Loc.layer r.t (Stable S N) (m*n) ((c : Stable S N)^n * θ x))) hb
    _ = omegaOnUnreducedCech51 AlgEquiv.refl G r V (originalUnreducedThetaLoc53 F G θ l r z) :=
      congrArg (omegaOnUnreducedCech51 AlgEquiv.refl G r V) hl.symm
    _ = _ := hv

#print axioms originalOrdinaryPushAtClearedLayer53
#print axioms originalOrdinaryIntrinsicUndo53
end CechSupport.Lift.OriginalReductionPC
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
