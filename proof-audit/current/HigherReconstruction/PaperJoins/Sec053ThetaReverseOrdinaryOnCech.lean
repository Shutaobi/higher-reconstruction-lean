import HigherReconstruction.PaperJoins.Sec053OrdinaryThetaAtOriginalLayer

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open FiniteQuotient FiniteQuotient.Standard D5Contact.Formal.Geometry
open Fibre Fibre.Frame ResidueDual IsLocalRing
open CechSupport CechSupport.Lift.OriginalReductionPC
universe u

namespace CechSupport.Lift.OriginalReductionPC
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

/-- The direction is contravariant in the test fraction.  The initial
cochain is not fixed by theta; this reads its actual ordinary push. -/
theorem originalOrdinaryPushOnReverseFraction53
    (hF : (Ideal.span ({algebraMap R (Subalgebra.center R (Stable R M)) l.t} :
        Set (Subalgebra.center R (Stable R M)))).radical =
        (⊥ : Ideal (Subalgebra.center R (Stable R M))).jacobson)
    (hG : (Ideal.span ({algebraMap S (Subalgebra.center S (Stable S N)) r.t} :
        Set (Subalgebra.center S (Stable S N)))).radical =
        (⊥ : Ideal (Subalgebra.center S (Stable S N))).jacobson) :
    ∃ (m : ℕ) (c : Subring.center (Stable R M)),
      (algebraMap R (Stable R M) l.t)^m =
        θ.symm (algebraMap S (Stable S N) r.t) * (c : Stable R M) ∧
      ∀ (f : List (Stable R M) → Omega k D) (w : List (Stable S N)) (n : ℕ) (y : Stable S N),
        omegaOnUnreducedCech51 AlgEquiv.refl G r (FixedPhi.Ordinary.push (F.intrinsic G θ).change f w)
          (Loc.layer r.t (Stable S N) n y) =
        omegaOnUnreducedCech51 AlgEquiv.refl F l (f (w.map θ.symm))
          (Loc.layer l.t (Stable R M) (m*n) ((c : Stable R M)^n * θ.symm y)) := by
  obtain ⟨m,c,hc,_,_⟩ := originalUnreducedThetaCofinalAndSandwich53 G F θ.symm r l hG hF
  refine ⟨m,c,hc,?_⟩
  intro f w n y
  let f' := FixedPhi.Ordinary.push (F.intrinsic G θ).change f
  let w' := w.map θ.symm
  have rwWord : w'.map θ = w := by
    change (w.map θ.symm).map θ = w
    simp [List.map_map,Function.comp_def]
  have rwCochain := originalOrdinaryIntrinsicUndo53 F G θ f
  have h := originalOrdinaryPushAtClearedLayer53 G F θ.symm r l m c hc f' w' n y
  calc
    _ = omegaOnUnreducedCech51 AlgEquiv.refl G r (f' (w'.map θ))
        (Loc.layer r.t (Stable S N) n y) :=
      congrArg (fun o : Omega k E => omegaOnUnreducedCech51 AlgEquiv.refl G r o
        (Loc.layer r.t (Stable S N) n y)) (congrArg f' rwWord.symm)
    _ = omegaOnUnreducedCech51 AlgEquiv.refl F l
        (FixedPhi.Ordinary.push (G.intrinsic F θ.symm).change f' w')
        (Loc.layer l.t (Stable R M) (m*n) ((c : Stable R M)^n * θ.symm y)) := h.symm
    _ = _ := congrArg (fun o : Omega k D => omegaOnUnreducedCech51 AlgEquiv.refl F l o
        (Loc.layer l.t (Stable R M) (m*n) ((c : Stable R M)^n * θ.symm y)))
      (congrFun rwCochain w')

#print axioms originalOrdinaryPushOnReverseFraction53
end CechSupport.Lift.OriginalReductionPC
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
