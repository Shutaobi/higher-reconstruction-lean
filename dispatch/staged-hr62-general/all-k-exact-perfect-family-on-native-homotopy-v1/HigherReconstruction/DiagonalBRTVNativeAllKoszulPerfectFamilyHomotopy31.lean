import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawPerfectConeCriterion31
import HigherReconstruction.DiagonalBRTVActualKoszulHomotopyDerived31

/-! Read the original derived perfect divisor on the actual all-bounded
strict K homotopy quotient. Every strict representative of the same
homotopy arrow gives the same answer on its actual signed native cone.
There is no Hom-universe transport or quotient replacement here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))

include Q₁ a h₁ in
theorem nativeAllKoszulPerfectFamily_on_homotopyRep31
    {A B : KoszulBounded31 F} (f : A ⟶ B)
    {x : (nativeKoszulHomotopyProjection31 F).obj A ⟶
      (nativeKoszulHomotopyProjection31 F).obj B}
    (hx : (nativeKoszulHomotopyProjection31 F).map f = x) :
    nativeKoszulPerfectConeFamily31 s ((nativeKoszulHomotopyToDerived31 F).map x) ↔
      nativeAllKoszulPerfectLabel31 s (nativeKoszulCone31 f) := by
  subst x
  rw [nativeKoszulHomotopyToDerived_map31]
  exact nativeAllKoszulPerfectFamily_on_raw31 s Q₁ a h₁ f

include Q₁ a h₁ in
theorem nativeAllKoszulPerfectFamily_on_homotopy31
    {A B : KoszulBounded31 F}
    (x : (nativeKoszulHomotopyProjection31 F).obj A ⟶
      (nativeKoszulHomotopyProjection31 F).obj B) :
    nativeKoszulPerfectConeFamily31 s ((nativeKoszulHomotopyToDerived31 F).map x) ↔
      ∃ f : A ⟶ B, (nativeKoszulHomotopyProjection31 F).map f = x ∧
        nativeAllKoszulPerfectLabel31 s (nativeKoszulCone31 f) := by
  constructor
  · intro hx
    have h : Function.Surjective
        ((nativeKoszulHomotopyProjection31 F).map (X:=A) (Y:=B)) :=
      (nativeKoszulHomotopyProjection31 F).map_surjective
    obtain ⟨f,hf⟩ := h x
    exact ⟨f,hf,(nativeAllKoszulPerfectFamily_on_homotopyRep31 s Q₁ a h₁ f hf).mp hx⟩
  · rintro ⟨f,hf,hC⟩
    exact (nativeAllKoszulPerfectFamily_on_homotopyRep31 s Q₁ a h₁ f hf).mpr hC

#print axioms nativeAllKoszulPerfectFamily_on_homotopyRep31
#print axioms nativeAllKoszulPerfectFamily_on_homotopy31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
