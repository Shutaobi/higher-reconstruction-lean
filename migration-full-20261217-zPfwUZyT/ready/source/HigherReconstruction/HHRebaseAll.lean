import HigherReconstruction.HHRebaseComparisons
import HigherReconstruction.HHPrimitiveAllExt

/-!
# The labelled matrix on all simple modules, without a dimension input

Source and target entries are computed from their own dg algebras.
The second calculation uses s ↦ φ⁻¹(s) on each right module.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Rebase
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open scoped TensorProduct

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q] (φ : R ≃ₐ[k] S)
  {M : Model k A R} {N : Model k B S} {U : Model k J S}


variable {Q₁ J₁ : Type u} [Ring Q₁] [Algebra k Q₁] {U₁ : Model k J₁ R}
  (P₁ : DGSide U₁ Q₁) (P₂ : DGSide U Q)

def transportedAct (X : Type u)
    [AddCommGroup X] [Module k X] [Module Rᵐᵒᵖ X] [IsScalarTower k Rᵐᵒᵖ X] :
    RightAct k S X := by
  letI := restriction (AlgEquiv.op φ.symm) X
  letI := restrict_tower (AlgEquiv.op φ.symm) X
  exact rightAct k S X

abbrev transportedExt (X Y : Type u)
    [AddCommGroup X] [Module k X] [Module Rᵐᵒᵖ X] [IsScalarTower k Rᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Rᵐᵒᵖ Y] [IsScalarTower k Rᵐᵒᵖ Y] (d : ℤ) :=
  NormalH P₂ (transportedAct φ X) (transportedAct φ Y) d

theorem transported_rank (i : Pair k R) (d : ℤ) :
    Module.finrank k (Intrinsic.Ext P₂ (pair φ i).1.carrier (pair φ i).2.carrier d) =
      Module.finrank k (transportedExt φ P₂ i.1.carrier i.2.carrier d) := by
  have e : linearNormal P₂ (rightAct k S (pair φ i).1.carrier)
      (rightAct k S (pair φ i).2.carrier) =
      linearNormal P₂ (transportedAct φ i.1.carrier) (transportedAct φ i.2.carrier) := rfl
  exact congrArg (fun D : LinearSystem k => Module.finrank k (D.H (d-1))) e

def Matches (d : ℤ) : Prop :=
  ∀ (X Y : Type u) [AddCommGroup X] [Module k X] [Module Rᵐᵒᵖ X]
    [IsScalarTower k Rᵐᵒᵖ X] [IsSimpleModule Rᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Rᵐᵒᵖ Y]
    [IsScalarTower k Rᵐᵒᵖ Y] [IsSimpleModule Rᵐᵒᵖ Y],
    Module.finrank k (Intrinsic.Ext P₁ X Y d) =
      Module.finrank k (transportedExt φ P₂ X Y d)

variable {P₁ P₂} (L₁ : Resolutions P₁) (L₂ : Resolutions P₂) {d : ℤ}
  {Z : Type u} [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [Module.Finite Z R] (I : Ideal Z) (hI : I ≤ Ideal.jacobson ⊥)
  (residue : Function.Surjective (algebraMap k (Z ⧸ I)))

set_option maxHeartbeats 720000 in
include hI residue in
theorem matches_iff : Matches φ P₁ P₂ d ↔ matrices φ L₁ L₂ d := by
  constructor
  · intro h i
    rw [← (Intrinsic.compute L₂ (pair φ i) d).finrank_eq,← (Intrinsic.compute L₁ i d).finrank_eq,
      transported_rank φ P₂ i d]
    exact (h i.1.carrier i.2.carrier).symm
  · intro h X Y _ _ _ _ _ _ _ _ _ _
    let i : Pair k R :=
      (Intrinsic.simple (R:=R) I hI residue X,Intrinsic.simple (R:=R) I hI residue Y)
    have e := h i
    rw [← (Intrinsic.compute L₂ (pair φ i) d).finrank_eq,← (Intrinsic.compute L₁ i d).finrank_eq,
      transported_rank φ P₂ i d] at e
    exact e.symm

end HigherReconstruction.HHPrimitive.Rebase
