import HigherReconstruction.PeifferSplitPair

/-! # The degree-three matrix from BCL restriction and IW duality

The source and target of restriction are the normalized complexes over
the two actual algebras. Gldim and CY impose no condition on the Ext
of Q itself. There is no promised splitting, orthogonality or diagonal
matrix in either external input.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR
open HHPrimitive COS HHBarMap
universe u

open Rebase
variable {k Λ A I Q : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Nontrivial Λ]
  [Ring A] [Algebra k A] [Ring Q] [Algebra k Q]
  {U : Model k I A} (P : DGSide U Q) (q : Λ →ₐ[k] A)


def Restriction : Prop :=
  ∀ (X Y : Type u) [AddCommGroup X] [Module k X] [Module Aᵐᵒᵖ X]
    [IsScalarTower k Aᵐᵒᵖ X] [AddCommGroup Y] [Module k Y] [Module Aᵐᵒᵖ Y]
    [IsScalarTower k Aᵐᵒᵖ Y] [FiniteDimensional k X] [FiniteDimensional k Y] (i : ℤ),
    letI := res q X
    letI := res q Y
    letI := tower q X
    letI := tower q Y
    Nonempty (Intrinsic.Ext P X Y i ≃ₗ[k] Ext k Λ X Y i)

def GlobalBound (k Λ : Type u) [Field k] [Ring Λ] [Algebra k Λ] [Nontrivial Λ] : Prop :=
  ∀ (X Y : Type u) [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X]
    [IsScalarTower k Λᵐᵒᵖ X] [AddCommGroup Y] [Module k Y] [Module Λᵐᵒᵖ Y]
    [IsScalarTower k Λᵐᵒᵖ Y] (i : ℤ), 3 < i → Subsingleton (Ext k Λ X Y i)

def RightCY (k Λ : Type u) [Field k] [Ring Λ] [Algebra k Λ] [Nontrivial Λ] : Prop :=
  ∀ (X Y : Type u) [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X]
    [IsScalarTower k Λᵐᵒᵖ X] [AddCommGroup Y] [Module k Y] [Module Λᵐᵒᵖ Y]
    [IsScalarTower k Λᵐᵒᵖ Y] [FiniteDimensional k X] [FiniteDimensional k Y],
    Nonempty (Ext k Λ X Y 3 ≃ₗ[k] ((Y →ₗ[Λᵐᵒᵖ] X) →ₗ[k] k))

variable (Z : Type u) [CommRing Z] [IsLocalRing Z] [Algebra k Z] [Algebra Z A]
  [IsScalarTower k Z A] [Module.Finite Z A]
  (residue : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z)))
  (bcl : Restriction P q)

include residue bcl in
theorem above (gd : GlobalBound k Λ) : Intrinsic.Above P 3 := by
  intro X Y _ _ _ _ _ _ _ _ _ _ i hi
  haveI := HHSemi.local_right_finite k Z A X residue
  haveI := HHSemi.local_right_finite k Z A Y residue
  letI := res q X
  letI := res q Y
  letI := tower q X
  letI := tower q Y
  obtain ⟨e⟩ := bcl X Y i
  haveI := gd X Y i hi
  exact e.injective.subsingleton

include residue bcl in
theorem delta (surj : Function.Surjective q) (roots : Block.RootCondition k)
    (cy : RightCY k Λ) : TopDelta P 3 := by
  intro X Y _ _ _ _ _ _ _ _ _ _
  haveI := HHSemi.local_right_finite k Z A X residue
  haveI := HHSemi.local_right_finite k Z A Y residue
  letI := res q X
  letI := res q Y
  letI := tower q X
  letI := tower q Y
  haveI := simple q X surj
  haveI := simple q Y surj
  obtain ⟨b⟩ := bcl X Y 3
  obtain ⟨d⟩ := cy X Y
  have h := same q X Y surj
  let data : Spine.CYPair k (Nonempty (X ≃ₗ[Aᵐᵒᵖ] Y))
      (Module.finrank k (Intrinsic.Ext P X Y 3)) :=
    { Hom := Y →ₗ[Λᵐᵒᵖ] X
      ExtQ := Intrinsic.Ext P X Y 3
      ExtΛ := Ext k Λ X Y 3
      dimension := rfl
      restriction := b
      duality := d
      split := fun e => diagonal roots (h.mpr e)
      orthogonal := fun e => off (fun eq => e (h.mp eq)) }
  classical
  exact data.delta

#print axioms above
#print axioms delta
end HigherReconstruction.PeifferBar.NCCR

