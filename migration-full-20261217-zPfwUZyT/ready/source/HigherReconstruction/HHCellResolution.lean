import HigherReconstruction.HHCellTower

/-!
# Starting the finite path from an honest resolution

We use the augmentation to embed each cohomology group into the
finite-dimensional source module. This gives all the initial finite
generation and vanishing conditions without assuming a finite-rank
resolution, bounded terms, or a dg representative of a cone tower.
-/
namespace HigherReconstruction.HHCells
open HHBarMap HHArityCone BarMarked BarCoderivation BarDesuspension BarTriangular
noncomputable section
universe u
variable {k A R Q X Y S T : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} {P : DGSide M Q}

open HHArityCone.Opposite
variable {U : RightAct k Rᵐᵒᵖ S} (D : Resolution (oppositeSide P) U)

def aug (i : ℤ) : H D.dg i →ₗ[k] S :=
  (LinearMap.range (boundary D.dg i)).liftQ
    (D.ε.comp (Z D.dg i).subtype) (by
      rintro _ ⟨x,rfl⟩
      exact D.chain x.val)

theorem aug_injective (i : ℤ) : Function.Injective (aug D i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨x,rfl⟩ := cls_surjective D.dg i z
  exact (cls_zero D.dg x).mpr (D.reflect i x.val x.property.1 x.property.2 hz)

theorem aug_exact : ExactFrom D.dg 1 := by
  intro i hi x hx dx
  exact D.reflect i x hx dx (D.ε_zero (by omega) hx)

variable (q : HHSemi.Presents P) [FiniteDimensional k S]

theorem aug_coherent : Coherent q D.dg := by
  intro i
  haveI : Module.Finite k (CH D.dg q i) := Module.Finite.of_injective (aug D i) (aug_injective D i)
  exact Module.Finite.of_restrictScalars_finite k R (CH D.dg q i)

variable [IsNoetherianRing R] (neg : ∀ i : ℤ, i < 0 → Module.Finite R (q.Graded i))

include q neg in
theorem resolution_path (p : ℤ) : Path (oppositeSide P) (-p) D.dg :=
  approximation q neg D.dg (aug_coherent D q) (aug_exact D) p

include q neg in
theorem normal_detected (U : RightAct k Rᵐᵒᵖ S) (W : RightAct k Rᵐᵒᵖ T) (p : ℤ) :
    Detected (normalResolution (oppositeSide P) U).dg W p :=
  (resolution_path (normalResolution (oppositeSide P) U) q neg p).detected W p
    (sep_normal _ U) (normal_projective _ U)

end
end HigherReconstruction.HHCells
