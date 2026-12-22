import HigherReconstruction.HHCellResolution
import HigherReconstruction.HHCellBound
import HigherReconstruction.HHOppositeExt
import HigherReconstruction.HHSemiSimple
import HigherReconstruction.HHDualSimple

/-!
# §4: finiteness of (4.2) by actual finite dg-cone attachments

No comparison to an abstract triangulated category, t-structure, or
representability premise is used. The only ring hypotheses for the
first three theorems are the degree-zero presentation, left
Noetherianity of R and finite generation on the LEFT of negative
cohomology of Q. We derive the conclusion for all finite-dimensional
modules, then specialize to simple modules over a centrally finite
algebra as in the manuscript. All degrees are conventional.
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
variable {B : Type u} {E : Model k B R}
variable (q : HHSemi.Presents P)
  (neg : ∀ i : ℤ, i < 0 → Module.Finite R (q.Graded i))

section Direct
variable [IsNoetherianRing R] [FiniteDimensional k S] [FiniteDimensional k T]
include q neg

theorem finite_left {U : RightAct k Rᵐᵒᵖ S}
    (D : Resolution (oppositeSide P) U) (W : RightAct k Rᵐᵒᵖ T) (p : ℤ) :
    Module.Finite k (ResolvedH D W p) := by
  let L := normalResolution (oppositeSide P) U
  haveI := finite_of_detected L W p (normal_detected q neg U W p)
  exact Module.Finite.equiv (transitionLinear L D W p)

theorem finite_right {U : RightAct k R S}
    (D : Resolution P U) (W : RightAct k R T) (p : ℤ) :
    Module.Finite k (ResolvedH D W p) := by
  haveI := finite_dual k S
  haveI := finite_dual k T
  let L := normalResolution (oppositeSide P) (dualAct W)
  haveI := finite_left q neg L (dualAct U) p
  exact finite_right_of_left U W M p
    ((barToNormal P U W p).trans (normalToResolved D W p))
    ((barToNormal (oppositeSide P) (dualAct W) (dualAct U) p).trans
      (normalToResolved L (dualAct U) p))

theorem finite_hh (U : RightAct k R S) (W : RightAct k R T) (p : ℤ)
    (a : Transition E M) (hm : E.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (E.d₁_unary M a.amap))) :
    Module.Finite k (HH E (homActions U W) p) := by
  let D := normalResolution P U
  haveI := finite_right q neg D W p
  exact Module.Finite.equiv (eq42ExtLinear D W a hm qi p).symm

end Direct

section Simple
variable {C : Type*} [CommRing C] [IsLocalRing C] [IsNoetherianRing C] [Algebra k C]
  [Algebra C R] [IsScalarTower k C R] [Module.Finite C R]
  (res : Function.Surjective (algebraMap k (C ⧸ IsLocalRing.maximalIdeal C)))
  [Module Rᵐᵒᵖ S] [IsScalarTower k Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S]
  [Module Rᵐᵒᵖ T] [IsScalarTower k Rᵐᵒᵖ T] [IsSimpleModule Rᵐᵒᵖ T]

include res q neg in
theorem simple_ext (D : Resolution P (rightAct k R S)) (p : ℤ) :
    Module.Finite k (ResolvedH D (rightAct k R T) p) := by
  letI := IsNoetherianRing.of_finite C R
  letI := HHSemi.local_right_finite k C R S res
  letI := HHSemi.local_right_finite k C R T res
  exact finite_right q neg D (rightAct k R T) p

include res in
theorem simple_hh (P : DGSide M Q) (a : Transition E M) (hm : E.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (E.d₁_unary M a.amap)))
    (coordinates : Function.Bijective E.zeroCoordinates)
    (fg : ∀ i : ℤ, i < 0 → Module.Finite R ((HHSemi.presents_minimal P a hm qi coordinates).Graded i))
    (p : ℤ) :
    Module.Finite k (HH E (homActions (rightAct k R S) (rightAct k R T)) p) := by
  letI := IsNoetherianRing.of_finite C R
  letI := HHSemi.local_right_finite k C R S res
  letI := HHSemi.local_right_finite k C R T res
  exact finite_hh (HHSemi.presents_minimal P a hm qi coordinates) fg
    (rightAct k R S) (rightAct k R T) p a hm qi

end Simple
end
end HigherReconstruction.HHCells
