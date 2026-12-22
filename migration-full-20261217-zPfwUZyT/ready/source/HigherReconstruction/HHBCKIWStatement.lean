import HigherReconstruction.HHBCKOrdinaryExt
import HigherReconstruction.IFResolved
import HigherReconstruction.IFCite

/-! TeX 2319–2327. The actual variance and domain of the finite-length
IW duality. The external conclusion is about arrows in the localized
category of ordinary right Λ-modules, not chosen dg resolutions.
The m-power torsion and finite-generation conditions are identical to
those of IFResolved.OnLengths. The conversion works for every resolution;
the opposite direction only needs existence of a bounded one. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.IW
open HHPrimitive HHPrimitive.COS HHBarMap HHArityCone
open FiniteQuotient Matlis IsLocalRing
universe u
set_option maxRecDepth 4200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 35000
variable {k R Λ E : Type u} [Field k] [CommRing R] [Ring Λ] [Nontrivial Λ]
    [Algebra k R] [Algebra k Λ] [Algebra R Λ] [IsLocalRing R]
    [AddCommGroup E] [Module k E] [Module R E] [IsScalarTower k R E]


def DerivedOnLengths (R k Λ E : Type u) [CommRing R] [Field k] [Ring Λ] [Nontrivial Λ]
    [IsLocalRing R] [Algebra k Λ] [Algebra R Λ] [AddCommGroup E] [Module R E]
    [Module k E] [Algebra k R] [IsScalarTower k R E] : Prop :=
  ∀ (X Y : Type u) [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X]
    [IsScalarTower k Λᵐᵒᵖ X] [AddCommGroup Y] [Module k Y] [Module Λᵐᵒᵖ Y]
    [IsScalarTower k Λᵐᵒᵖ Y] [Module.Finite Λᵐᵒᵖ X] [Module.Finite Λᵐᵒᵖ Y],
    letI := over R Λᵐᵒᵖ X
    letI := commute R Λᵐᵒᵖ X
    letI := over R Λᵐᵒᵖ Y
    (∃ n : ℕ, ∀ x : X, Matlis.Killed ((maximalIdeal R)^n) x) →
    (∃ n : ℕ, ∀ y : Y, Matlis.Killed ((maximalIdeal R)^n) y) →
    Nonempty (DerivedExt k Λ X Y 3 ≃ₗ[k] ((Y →ₗ[Λᵐᵒᵖ] X) →ₗ[R] E))

section
variable (X Y : Type u) [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X]
  [IsScalarTower k Λᵐᵒᵖ X] [AddCommGroup Y] [Module k Y]
  [Module Λᵐᵒᵖ Y] [IsScalarTower k Λᵐᵒᵖ Y]
  (D : HHBarMap.Resolution (algebra k Λ) (rightAct k Λ X))

def resolvedToDerived (i : ℤ) :
    ResolvedH D (rightAct k Λ Y) i ≃ₗ[k] DerivedExt k Λ X Y i :=
  (normalToResolved D (rightAct k Λ Y) i).symm.trans (ordinaryRead k Λ X Y i)

#print axioms resolvedToDerived
end

theorem to_resolutions (iw : DerivedOnLengths R k Λ E) : OnLengths R k Λ E := by
  intro X Y _ _ _ _ _ _ _ _ _ _
  letI := over R Λᵐᵒᵖ X
  letI := commute R Λᵐᵒᵖ X
  letI := over R Λᵐᵒᵖ Y
  refine fun hx hy D _ => ?_
  obtain ⟨e⟩ := iw X Y hx hy
  exact ⟨(resolvedToDerived X Y D 3).trans e⟩

theorem resolutions_iff (third : ThirdProjective Λᵐᵒᵖ) :
    DerivedOnLengths R k Λ E ↔ OnLengths R k Λ E := by
  refine ⟨to_resolutions,fun iw => ?_⟩
  intro X Y _ _ _ _ _ _ _ _ _ _
  letI := over R Λᵐᵒᵖ X
  letI := commute R Λᵐᵒᵖ X
  letI := over R Λᵐᵒᵖ Y
  refine fun hx hy => ?_
  obtain ⟨D,d⟩ := Ord.realize (Ord.shape k Λ) 3 (third X)
  obtain ⟨e⟩ := iw X Y hx hy D d
  exact ⟨(resolvedToDerived X Y D 3).symm.trans e⟩

#print axioms to_resolutions
#print axioms resolutions_iff
end HigherReconstruction.PeifferBar.NCCR.IW
end

/-! IW 2.22(2), 2.19(1) and 2.18, with unaltered geometric premises.
The duality conclusion concerns the actual localized Ext group.
This does not postulate any application to specific hypersurfaces,
to a derived quotient, or to a prescribed degree-zero arrow. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.IW
open HHPrimitive HHPrimitive.COS HHBarMap HHArityCone
open FiniteQuotient Matlis IsLocalRing
universe u
set_option maxRecDepth 4200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 35000
variable {k R Λ E : Type u} [Field k] [CommRing R] [Ring Λ] [Nontrivial Λ]
    [Algebra k R] [Algebra k Λ] [Algebra R Λ] [IsLocalRing R]
    [AddCommGroup E] [Module k E] [Module R E] [IsScalarTower k R E]


open D5Contact.Formal.Geometry FiniteQuotient.Recognition.Periodic

def NativeCriterion (k : Type u) [Field k] : Prop :=
  ∀ (S R : Type u) [CommRing S] [CommRing R] [Algebra S R] [Algebra k R]
    [IsNoetherianRing S] [IsLocalRing S] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R]
    (P : Type u) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.IsReflexive R P]
    (Λ : Type u) [Ring Λ] [Nontrivial Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    [Module.Finite R Λ]
    (E : Type u) [AddCommGroup E] [Module k E] [Module R E] [IsScalarTower k R E]
    [Module.Injective R E],
    Depth.Parameters S 4 → Hyp S R → Height.Normal R → PrimeGrowth.Three R →
    Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)) →
    (Λᵐᵒᵖ ≃ₐ[R] Module.End R P) →
    Depth.AtLeast R (Module.End R P) 3 →
    ThreeBound R Λᵐᵒᵖ →
    Matlis.Seed k (maximalIdeal R) E →
    DerivedOnLengths R k Λ E

theorem NativeCriterion.resolved (iw : NativeCriterion k) : Criterion k := by
  intro S R _ _ _ _ _ _ _ _ _ P _ _ _ _ Λ _ _ _ _ _ _ E _ _ _ _ _ sys h nor dim res e depth bound seed
  exact to_resolutions (iw S R P Λ E sys h nor dim res e depth bound seed)

#print axioms NativeCriterion
#print axioms NativeCriterion.resolved
end HigherReconstruction.PeifferBar.NCCR.IW
end
