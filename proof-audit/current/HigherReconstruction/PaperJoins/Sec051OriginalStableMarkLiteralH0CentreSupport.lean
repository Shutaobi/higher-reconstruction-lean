import HigherReconstruction.PeifferStableBase
import HigherReconstruction.PaperJoins.Sec051OriginalMCMCechCentralizerTransport

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open FiniteQuotient FiniteQuotient.Standard
universe u
variable (k : Type u) [Field k] {R M : Type u} [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

def originalStableToH0Centre51 :
    Subalgebra.center R (Stable R M) ≃ₐ[R] Subalgebra.center R ((Standard.C R M).A k) :=
  let b := Standard.actualBase (T:=R) (M:=M) k
  { Subring.centerCongr b.toRingEquiv with commutes' := fun r => Subtype.ext (b.commutes r) }

private theorem centreSupportAlongRingEquiv51 {S T : Type u} [CommRing S] [CommRing T]
    (e : S ≃+* T) (a : S) (b : T) (hab : e a = b)
    (hs : (Ideal.span ({a} : Set S)).radical = (⊥ : Ideal S).jacobson) :
    (Ideal.span ({b} : Set T)).radical = (⊥ : Ideal T).jacobson := by
  let f : S →+* T := e.toRingHom
  have hp : Ideal.map f (Ideal.span ({a} : Set S)) = Ideal.span ({b} : Set T) := by
    rw [Ideal.map_span,Set.image_singleton]
    exact congrArg (fun v : T => Ideal.span ({v} : Set T)) hab
  have hk : RingHom.ker f ≤ Ideal.span ({a} : Set S) :=
    (le_of_eq ((RingHom.injective_iff_ker_eq_bot f).mp e.injective)).trans bot_le
  have hj : Ideal.map f (⊥ : Ideal S).jacobson = (⊥ : Ideal T).jacobson := by
    simpa only [Ideal.map_bot] using
      (Ideal.map_jacobson_of_bijective (I:=(⊥ : Ideal S)) (f:=f) e.bijective)
  calc
    _ = (Ideal.map f (Ideal.span ({a} : Set S))).radical := congrArg Ideal.radical hp.symm
    _ = Ideal.map f (Ideal.span ({a} : Set S)).radical :=
      (Ideal.map_radical_of_surjective (f:=f) e.surjective hk).symm
    _ = Ideal.map f (⊥ : Ideal S).jacobson := congrArg (Ideal.map f) hs
    _ = _ := hj

/-- Specialize the ideal computation to the two original centres and the
one geometric scalar. No comparison of the centres of A and A/A_fl appears. -/
theorem originalStableToH0Support51 (t : R)
    (h : (centrePrincipal51 R (Stable R M) t).radical = centreJac51 R (Stable R M)) :
    (centrePrincipal51 R ((Standard.C R M).A k) t).radical =
      centreJac51 R ((Standard.C R M).A k) :=
  centreSupportAlongRingEquiv51
    (originalStableToH0Centre51 (R:=R) (M:=M) k).toRingEquiv
    (algebraMap R (Subalgebra.center R (Stable R M)) t)
    (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) t)
    ((originalStableToH0Centre51 (R:=R) (M:=M) k).commutes t) h

#print axioms originalStableToH0Support51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
