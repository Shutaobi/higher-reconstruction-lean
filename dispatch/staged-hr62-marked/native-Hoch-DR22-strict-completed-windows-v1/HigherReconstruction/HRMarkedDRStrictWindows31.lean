import HigherReconstruction.OddRoofDRWindows

/-! The strict use of Dolgushev--Rogers Theorem 2.2 is only injectivity
on components of the same completed polynomial interval model. The
limit of polynomial windows is taken before quotienting by paths. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 155000

abbrev DRWindowVertex31 (P : Palette k I) (j : Side) (M : ℤ) :=
  {x : Arrays P // MC P j M x}

def drWindowSetoid31 (P : Palette k I) (j : Side) (M : ℤ) : Setoid (DRWindowVertex31 P j M) where
  r a b := Relation.EqvGen (IntervalQuotient.Family P j M) a.val b.val
  iseqv := ⟨fun a => .refl a.val,fun e => .symm _ _ e,fun e d => .trans _ _ _ e d⟩

def drWindowComponentMap31 (P : Palette k I) {j l : Side} {M : ℤ}
    {R : Module.End k (Arrays P)} (D : DRData P j l M R) :
    Quotient (drWindowSetoid31 P j M) → Quotient (drWindowSetoid31 P l M) :=
  Quotient.map (fun a => (⟨R a.val,map_MC P D a.property⟩ : DRWindowVertex31 P l M))
    (fun a b e => by
      have h : Joined P j M a.val b.val :=
        (IntervalQuotient.joined_iff P j M a.val b.val).mpr ⟨a.property,b.property,e⟩
      exact ((IntervalQuotient.joined_iff P l M _ _).mp (map_joined P D h)).2.2)

def PublishedDR22StrictWindows31 (k I : Type) [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] : Prop :=
  ∀ (P : Palette k I) (j l : Side) (M : ℤ) (R : Module.End k (Arrays P))
    (D : DRData P j l M R), Function.Injective (drWindowComponentMap31 P D)

theorem drComponentInput_from_actual_window_injection31
    (H : PublishedDR22StrictWindows31 k I) : DRComponentInput k I := by
  intro P j l M R D x y hx hy e
  let a : DRWindowVertex31 P j M := ⟨x,hx⟩
  let b : DRWindowVertex31 P j M := ⟨y,hy⟩
  have image : drWindowComponentMap31 P D (Quotient.mk (drWindowSetoid31 P j M) a) =
      drWindowComponentMap31 P D (Quotient.mk (drWindowSetoid31 P j M) b) := by
    change Quotient.mk (drWindowSetoid31 P l M) ⟨R x,map_MC P D hx⟩ =
      Quotient.mk (drWindowSetoid31 P l M) ⟨R y,map_MC P D hy⟩
    exact Quotient.sound (((IntervalQuotient.joined_iff P l M _ _).mp e).2.2)
  exact (IntervalQuotient.joined_iff P j M x y).mpr
    ⟨hx,hy,Quotient.exact (H P j l M R D image)⟩

#print axioms drWindowComponentMap31
#print axioms drComponentInput_from_actual_window_injection31
end HigherReconstruction.OddRoof.Taylor.Prism
