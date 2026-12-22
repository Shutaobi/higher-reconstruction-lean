import HigherReconstruction.HHBCKIWStatement
import HigherReconstruction.HHBCKBCLStatement
import HigherReconstruction.HHRebaseSimple
import Mathlib.RingTheory.Artinian.Module
import HigherReconstruction.IJIW

/-! §5.3, lines 2307 and 2320–2330. Honest finite length over both
Λᵒᵖ and the central base for every original simple. No finiteness of the
simple over k is a premise. The maximal ideal itself acts by zero, so
the exponent supplied to IW is one. The labelled right modules of the
other side are the restrictions along φ⁻¹, not arbitrary representatives. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.IW
open HHPrimitive HHPrimitive.COS HHBarMap IsLocalRing
universe u
set_option maxRecDepth 6200
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000

variable {k R Λ A : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
    [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ] [Module.Finite R Λ]
    [Ring A] [Algebra k A]
    (q : Λ →ₐ[k] A) (hq : Function.Surjective q)
    (residue : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
    (X Y : Type u) [AddCommGroup X] [Module k X] [Module Aᵐᵒᵖ X]
    [IsScalarTower k Aᵐᵒᵖ X] [IsSimpleModule Aᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Aᵐᵒᵖ Y]
    [IsScalarTower k Aᵐᵒᵖ Y] [IsSimpleModule Aᵐᵒᵖ Y]

def Admissible (R k Λ X : Type u) [CommRing R] [IsLocalRing R] [Field k]
    [Ring Λ] [Algebra R Λ] [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X] : Prop :=
  letI := over R Λᵐᵒᵖ X
  IsSimpleModule Λᵐᵒᵖ X ∧ Module.Finite Λᵐᵒᵖ X ∧
  (∀ x : X, Matlis.Killed (maximalIdeal R) x) ∧
  FiniteDimensional k X ∧ IsNoetherian Λᵐᵒᵖ X ∧ IsArtinian Λᵐᵒᵖ X ∧
  IsNoetherian R X ∧ IsArtinian R X

include hq residue in
theorem admissible :
    letI := res q X
    Admissible R k Λ X := by
  letI := res q X
  letI := tower q X
  letI := simple q X hq
  letI := over R Λᵐᵒᵖ X
  letI := over_tower (k:=k) R Λᵐᵒᵖ X
  letI : IsScalarTower R Λᵐᵒᵖ X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI := HHSemi.cyclic_finite Λᵐᵒᵖ X
  letI : Module.Finite R X := Module.Finite.trans Λᵐᵒᵖ X
  letI := HHSemi.local_right_finite k R Λ X residue
  refine ⟨inferInstance,inferInstance,?_,inferInstance,
    isNoetherian_of_tower k inferInstance,isArtinian_of_tower k inferInstance,
    isNoetherian_of_tower k inferInstance,isArtinian_of_tower k inferInstance⟩
  exact fun x a ha => HHSemi.central_kill Λᵐᵒᵖ (maximalIdeal R)
    (maximalIdeal_le_jacobson ⊥) a ha x

variable [Nontrivial Λ] {E : Type u} [AddCommGroup E] [Module k E] [Module R E]
  [IsScalarTower k R E]

def OnPair (R k Λ E X Y : Type u) [CommRing R] [Field k] [Ring Λ] [Nontrivial Λ]
    [Algebra k R] [Algebra k Λ] [Algebra R Λ] [IsLocalRing R]
    [AddCommGroup E] [Module k E] [Module R E] [IsScalarTower k R E]
    [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X] [IsScalarTower k Λᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Λᵐᵒᵖ Y] [IsScalarTower k Λᵐᵒᵖ Y] : Prop :=
  letI := over R Λᵐᵒᵖ X
  letI := commute R Λᵐᵒᵖ X
  Admissible R k Λ X ∧ Admissible R k Λ Y ∧
  Nonempty (DerivedExt k Λ X Y 3 ≃ₗ[k] ((Y →ₗ[Λᵐᵒᵖ] X) →ₗ[R] E))

include hq residue in
theorem at_pair (iw : DerivedOnLengths R k Λ E) :
    letI := res q X
    letI := res q Y
    letI := tower q X
    letI := tower q Y
    OnPair R k Λ E X Y := by
  letI := res q X
  letI := res q Y
  letI := tower q X
  letI := tower q Y
  have hx := admissible q hq residue X
  have hy := admissible q hq residue Y
  letI : Module.Finite Λᵐᵒᵖ X := hx.2.1
  letI : Module.Finite Λᵐᵒᵖ Y := hy.2.1
  exact ⟨hx,hy,iw X Y ⟨1,by rw [pow_one]; exact hx.2.2.1⟩
    ⟨1,by rw [pow_one]; exact hy.2.2.1⟩⟩

include residue in
theorem marked_pair (W : HAdjoin.Data k Λ)
    (φ : A ≃ₐ[k] W.words.fragment.H0) (iw : DerivedOnLengths R k Λ E) :
    letI := Rebase.restriction (AlgEquiv.op φ.symm) X
    letI := Rebase.restriction (AlgEquiv.op φ.symm) Y
    letI := Rebase.restrict_tower (AlgEquiv.op φ.symm) X
    letI := Rebase.restrict_tower (AlgEquiv.op φ.symm) Y
    letI := res W.words.fragment.q X
    letI := res W.words.fragment.q Y
    letI := tower W.words.fragment.q X
    letI := tower W.words.fragment.q Y
    OnPair R k Λ E X Y := by
  letI := Rebase.restriction (AlgEquiv.op φ.symm) X
  letI := Rebase.restriction (AlgEquiv.op φ.symm) Y
  letI := Rebase.restrict_tower (AlgEquiv.op φ.symm) X
  letI := Rebase.restrict_tower (AlgEquiv.op φ.symm) Y
  letI := Rebase.restrict_simple (AlgEquiv.op φ.symm) X
  letI := Rebase.restrict_simple (AlgEquiv.op φ.symm) Y
  exact at_pair W.words.fragment.q W.words.fragment.q_surjective residue X Y iw

#print axioms admissible
#print axioms at_pair
#print axioms marked_pair
end HigherReconstruction.PeifferBar.NCCR.IW
end

/-! Apply the single IW criterion twice to the original two orders. Both
simple inputs are the same, with the second action forced by φ⁻¹. The
Matlis hull, λ, quotient and target of each action are the original ones. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order
open HHPrimitive COS HHBarMap NCCR NCCR.IW HHArityCone
open FiniteQuotient FiniteQuotient.Standard IsLocalRing
universe u
set_option maxRecDepth 7200
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 200000
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
  [IsAdicComplete (maximalIdeal R) R] (A : Order k R M)

theorem native_lengths (iw : NativeCriterion k) :
    DerivedOnLengths R k (Module.End R (R × M)) A.hull.E := by
  obtain ⟨ref,d,θ,_⟩ := A.variance
  letI : Module.IsReflexive R (Module.Dual R (R × M)) := ref
  exact iw A.S R (Module.Dual R (R × M)) (Module.End R (R × M)) A.hull.E
    A.sys A.eqn A.normal A.dim A.res θ d A.bounds A.hull.seed

variable {U N : Type u} [CommRing U] [Algebra k U]
  [IsLocalRing U] [IsNoetherianRing U] [IsDomain U]
  [AddCommGroup N] [Module U N] [Module.Finite U N] [Module k N] [IsScalarTower k U N]
  [IsAdicComplete (maximalIdeal U) U] (B : Order k U N)


theorem original_simples (φ : ((C R M).A k) ≃ₐ[k] ((C U N).A k)) (iw : NativeCriterion k)
    (X Y : Type u) [AddCommGroup X] [Module k X] [Module ((C R M).A k)ᵐᵒᵖ X]
    [IsScalarTower k ((C R M).A k)ᵐᵒᵖ X] [IsSimpleModule ((C R M).A k)ᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module ((C R M).A k)ᵐᵒᵖ Y]
    [IsScalarTower k ((C R M).A k)ᵐᵒᵖ Y] [IsSimpleModule ((C R M).A k)ᵐᵒᵖ Y] :
    (letI := NCCR.res ((C R M).read k) X
     letI := NCCR.res ((C R M).read k) Y
     letI := NCCR.tower ((C R M).read k) X
     letI := NCCR.tower ((C R M).read k) Y
     OnPair R k (Module.End R (R × M)) A.hull.E X Y) ∧
    (letI := Rebase.restriction (AlgEquiv.op φ.symm) X
     letI := Rebase.restriction (AlgEquiv.op φ.symm) Y
     letI := Rebase.restrict_tower (AlgEquiv.op φ.symm) X
     letI := Rebase.restrict_tower (AlgEquiv.op φ.symm) Y
     letI := NCCR.res ((C U N).read k) X
     letI := NCCR.res ((C U N).read k) Y
     letI := NCCR.tower ((C U N).read k) X
     letI := NCCR.tower ((C U N).read k) Y
     OnPair U k (Module.End U (U × N)) B.hull.E X Y) := by
  exact ⟨at_pair ((C R M).read k) ((C R M).laws k).onto A.res X Y
      (A.native_lengths iw),
    marked_pair B.res X Y ((C U N).data k) φ (B.native_lengths iw)⟩

#print axioms native_lengths
#print axioms original_simples
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order
end
