import HigherReconstruction.HHRebaseCohomHead
import HigherReconstruction.HHRebaseResolution
import HigherReconstruction.HHPrimitivePostnikov

/-!
# The three comparisons are precisely their φ-labelled versions

In particular, the head on the target side is formed over S *before*
restriction; neither Jacobson radical is replaced by a central ideal.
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
  {P₁ : DGSide U₁ Q₁} {P : DGSide U Q}

def matrices (L₁ : Resolutions P₁) (L₂ : Resolutions P) (d : ℤ) : Prop :=
  ∀ i, Module.finrank k (pairLinear L₂ (pair φ i) d) = Module.finrank k (pairLinear L₁ i d)

theorem matrix_iff (L₁ : Resolutions P₁) (L₂ : Resolutions P) (d : ℤ) :
    SameMatrix L₁ (resolutions φ L₂) d ↔ matrices φ L₁ L₂ d :=
  forall_congr' fun i => by rw [extRank]

variable (h₁ : HHSemi.Presents P₁) (h : HHSemi.Presents P)
  (p : HHSemi.Presents (dg φ P)) (i : ℤ)

def layers : Prop :=
  letI := cohomModule h₁ i
  letI := cohomModule h i
  letI := restriction (env φ) (h.Graded i)
  Nonempty (h₁.Graded i ≃ₗ[Env k R] h.Graded i)

def heads : Prop :=
  letI := cohomModule h₁ i
  letI := cohomModule h i
  letI := restriction (env φ) (Head k S (h.Graded i))
  Nonempty (Head k R (h₁.Graded i) ≃ₗ[Env k R] Head k S (h.Graded i))

theorem layers_iff : SameLayer h₁ p i ↔ layers φ h₁ h i := by
  letI := cohomModule h₁ i
  letI := cohomModule p i
  letI := cohomModule h i
  letI := restriction (env φ) (h.Graded i)
  constructor
  · rintro ⟨f⟩
    exact ⟨f.trans (layerEquiv φ h p i)⟩
  · rintro ⟨f⟩
    exact ⟨f.trans (layerEquiv φ h p i).symm⟩

theorem heads_iff : SameHead h₁ p i ↔ heads φ h₁ h i := by
  letI := cohomModule h₁ i
  letI := cohomModule p i
  letI := cohomModule h i
  letI := restriction (env φ) (Head k S (h.Graded i))
  constructor
  · rintro ⟨f⟩
    exact ⟨f.trans (layerHead φ h p i)⟩
  · rintro ⟨f⟩
    exact ⟨f.trans (layerHead φ h p i).symm⟩

end HigherReconstruction.HHPrimitive.Rebase
