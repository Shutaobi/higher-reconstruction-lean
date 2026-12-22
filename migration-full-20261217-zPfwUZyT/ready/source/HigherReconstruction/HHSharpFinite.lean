import HigherReconstruction.HHSharpMinimal
import HigherReconstruction.HHSharpExamples
import HigherReconstruction.HHDGCoordinates

/-! # Finiteness for the same H⁰-actions used in finite Postnikov determination.

These are finite left modules, not simply graded sets. The result is
derived first over an arbitrary presented R with a finite k-layer and
then applied to every finite alphabet (including the empty alphabet).
-/
noncomputable section
namespace HigherReconstruction.HHSharp
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J Q R A V : Type u} [Field k] [Ring Q] [Algebra k Q] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]
  {M : Model k A R} {P : DGSide M Q}

open HigherReconstruction.HHSemi HigherReconstruction.HHPrimitive

namespace Grading
variable (D : Grading k Q R)

theorem present (z : D.ZeroPart) : Presents D.side :=
  presents_minimal D.side D.same (Cut.minUnary D.minimal) D.same_quasi (D.coordinates z)

theorem finite_classes (q : Presents D.side) (i : ℤ) (f : Module.Finite k (D.W i)) :
    Module.Finite R (q.Graded i) := by
  have l : cycles D.side i ≤ D.W i := by rw [← D.weight_eq];exact inf_le_left
  haveI : Module.Finite k (cycles D.side i) :=
    Module.Finite.of_injective (Submodule.inclusion l) (Submodule.inclusion_injective l)
  haveI : Module.Finite k (Cohom D.side i) :=
    Module.Finite.of_surjective (cls D.side i) (cls_surjective D.side i)
  exact Module.Finite.of_restrictScalars_finite k R (q.Graded i)

end Grading

namespace TensorWords
variable (k I) (g : I → ℤ) (neg : ∀ a, g a ≤ -1)

theorem finite_cohom [Finite I] (i : ℤ) :
    Module.Finite k (((graded k I g neg).present (zeroPart k I g neg)).Graded i) :=
  Grading.finite_classes (graded k I g neg)
    ((graded k I g neg).present (zeroPart k I g neg)) i (finite_layer k I g neg i)

end TensorWords

end HigherReconstruction.HHSharp
