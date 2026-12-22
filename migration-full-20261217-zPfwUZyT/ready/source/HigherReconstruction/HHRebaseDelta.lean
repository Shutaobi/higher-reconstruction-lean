import HigherReconstruction.HHRebaseIntrinsic

/-!
# §4: transport of Kronecker matrices

Restriction along an algebra equivalence preserves *and reflects*
isomorphism of modules, so equality of the two identity matrices is
automatic for every induced labelling.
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


theorem equivalent_iff (X Y : Type u) [AddCommGroup X] [Module S X]
    [AddCommGroup Y] [Module S Y] :
    letI := restriction φ X
    letI := restriction φ Y
    Nonempty (X ≃ₗ[R] Y) ↔ Nonempty (X ≃ₗ[S] Y) := by
  letI := restriction φ X
  letI := restriction φ Y
  constructor
  · rintro ⟨f⟩
    let g : X →ₗ[S] Y :=
      { toFun := f
        map_add' := f.map_add
        map_smul' := by
          intro s x
          obtain ⟨r,rfl⟩ := φ.surjective s
          exact f.map_smul r x }
    exact ⟨LinearEquiv.ofBijective g f.bijective⟩
  · rintro ⟨f⟩
    let g : X →ₗ[R] Y :=
      { toFun := f
        map_add' := f.map_add
        map_smul' := fun r x => f.map_smul (φ r) x }
    exact ⟨LinearEquiv.ofBijective g f.bijective⟩

variable {Q₁ J₁ : Type u} [Ring Q₁] [Algebra k Q₁] {U₁ : Model k J₁ R}
  (P₁ : DGSide U₁ Q₁) (P₂ : DGSide U Q)
open scoped Classical

def TopDelta (d : ℤ) : Prop :=
  ∀ (X Y : Type u) [AddCommGroup X] [Module k X] [Module Rᵐᵒᵖ X]
    [IsScalarTower k Rᵐᵒᵖ X] [IsSimpleModule Rᵐᵒᵖ X]
    [AddCommGroup Y] [Module k Y] [Module Rᵐᵒᵖ Y]
    [IsScalarTower k Rᵐᵒᵖ Y] [IsSimpleModule Rᵐᵒᵖ Y],
    Module.finrank k (Intrinsic.Ext P₁ X Y d) =
      if Nonempty (X ≃ₗ[Rᵐᵒᵖ] Y) then 1 else 0

set_option maxHeartbeats 850000 in
theorem matches_delta {d : ℤ} (delta : TopDelta P₁ d) (delta' : TopDelta P₂ d) :
    Matches φ P₁ P₂ d := by
  intro X Y _ _ _ _ _ _ _ _ _ _
  letI := restriction (AlgEquiv.op φ.symm) X
  letI := restrict_tower (AlgEquiv.op φ.symm) X
  letI := restrict_simple (AlgEquiv.op φ.symm) X
  letI := restriction (AlgEquiv.op φ.symm) Y
  letI := restrict_tower (AlgEquiv.op φ.symm) Y
  letI := restrict_simple (AlgEquiv.op φ.symm) Y
  have e : linearNormal P₂ (rightAct k S X) (rightAct k S Y) =
      linearNormal P₂ (transportedAct φ X) (transportedAct φ Y) := rfl
  have dim : Module.finrank k (Intrinsic.Ext P₂ X Y d) =
      Module.finrank k (transportedExt φ P₂ X Y d) :=
    congrArg (fun D : LinearSystem k => Module.finrank k (D.H (d-1))) e
  rw [← dim, delta X Y, delta' X Y]
  have iso : Nonempty (X ≃ₗ[Sᵐᵒᵖ] Y) ↔ Nonempty (X ≃ₗ[Rᵐᵒᵖ] Y) :=
    equivalent_iff (AlgEquiv.op φ.symm) X Y
  simp only [iso]

end HigherReconstruction.HHPrimitive.Rebase
