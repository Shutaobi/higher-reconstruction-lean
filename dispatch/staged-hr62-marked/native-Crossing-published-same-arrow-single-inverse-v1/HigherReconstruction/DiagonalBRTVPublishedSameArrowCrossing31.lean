import HigherReconstruction.DiagonalBRTVFramedTaylorPostToTarget31
import HigherReconstruction.DiagonalBRTVOriginalSingleAInfinityInverse31
import HigherReconstruction.DiagonalBRTVStrictCrossingBackwardOnly31

/-! Keller (quoting Prouté), Introduction to A-infinity algebras and
modules, §3.7(b): on one actual strict dg quasi-isomorphism obtain its
A-infinity inverse, with the unary part of a right-inverse homotopy.
Both compositions and the remaining original crossing are internal. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.BarMarked HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold HigherReconstruction.DiagonalTower
universe u w

def PublishedSingleArrowHomotopyInverse31 (k : Type u) [Field k] : Prop :=
  ∀ {D E : DiagonalDGA.Algebra.{u,w} k} {A B : Type w} {g : A → ℤ} {h : B → ℤ}
      {r : Ops k A} {s : Ops k B}
      (U : Presented D g r) (V : Presented E h s)
      (f : DiagonalDGA.Morphism (RingHom.id k) D E),
    Quasi f.f → Nonempty (Presented.OriginalSingleInverse31 U V f)

theorem crossing_backward_from_actual_homotopy_inverse31 {k : Type u} [Field k]
    (H : PublishedSingleArrowHomotopyInverse31.{u,w} k) : CrossingBackward31.{u,w} k := by
  intro D E A B g h r s U V f hf L i m pl b
  obtain ⟨q⟩ := H U V f hf
  obtain ⟨t⟩ := b
  exact ⟨V.framedTaylorPost_toTarget31 U q.grade q.chain
    (Presented.originalSingleInverse_quasi31 U V f hf q) t⟩

theorem crossing_from_published_same_arrow_inverse31 {k : Type u} [Field k]
    (H : PublishedSingleArrowHomotopyInverse31.{u,w} k) : Crossing.{u,w} k :=
  crossing_from_actual_single_inverse31 (crossing_backward_from_actual_homotopy_inverse31 H)

#print axioms crossing_backward_from_actual_homotopy_inverse31
#print axioms crossing_from_published_same_arrow_inverse31
end HigherReconstruction.ContactDescent.Small.Bridge
