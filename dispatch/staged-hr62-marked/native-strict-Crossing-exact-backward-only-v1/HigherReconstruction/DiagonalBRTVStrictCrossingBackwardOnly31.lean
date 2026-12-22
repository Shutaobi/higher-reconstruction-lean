import HigherReconstruction.DiagonalBRTVStrictPresentedPostToTarget31
import HigherReconstruction.PeifferCountStep

/-! Only the reverse of a single genuine strict quasi-isomorphism is
left to the external A-infinity homotopy inverse theorem. Forward
composition, both actual frame identifications, and path induction
are internal Lean arguments. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.BarMarked HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold HigherReconstruction.DiagonalTower
universe u w

def CrossingBackward31 (k : Type u) [Field k] : Prop :=
  ∀ {D E : DiagonalDGA.Algebra.{u,w} k} {A B : Type w} {g : A → ℤ} {h : B → ℤ}
      {r : Ops k A} {s : Ops k B},
    Presented D g r → Presented E h s →
    ∀ (f : DiagonalDGA.Morphism (RingHom.id k) D E), Quasi f.f →
    ∀ {L : Type} {i : L → ℤ} {m : Ops k L}, Plain i m →
      Nonempty (ToTarget i m h s) → Nonempty (ToTarget i m g r)

theorem crossing_from_actual_single_inverse31 {k : Type u} [Field k]
    (back : CrossingBackward31.{u,w} k) : Crossing.{u,w} k := by
  intro D E A B g h r s U V f hf L i m pl
  constructor
  · rintro ⟨t⟩
    exact ⟨U.strictFramePost_toTarget31 V f hf t⟩
  · exact back U V f hf pl

#print axioms crossing_from_actual_single_inverse31
end HigherReconstruction.ContactDescent.Small.Bridge
