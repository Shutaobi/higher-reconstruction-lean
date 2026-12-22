import HigherReconstruction.GAArms

/-!
# The quotient represents the disjoint preprojective presentation
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted
open Edge
universe u
variable {K B : Type u} [Field K] [Ring B] [Algebra K B]


/-- Universal property against arbitrary four-slot diagrams, retaining the
single empty slot to avoid changing the labels of the surviving vertices. -/
def Represents (K : Type u) [Field K] [Algebra K B] (L : Arms B) : Prop :=
  ∀ {T : Type u} [Ring T] [Algebra K T] (M : Arms T),
    ∃! f : B →ₐ[K] T, (∀ i, f (L.E i) = M.E i) ∧ f L.U = M.U ∧
      f L.V' = M.V' ∧ f L.P = M.P ∧ f L.Q' = M.Q'

variable {D : Undeformed K B} (p : Presented D)

def remaining := arms (full D p) (missing D)

theorem components : Represents K (remaining p) := by
  intro T instT algT M
  let f := project p (M.pad K) (M.unital K) M.gone
  have he (i : V) : f ((strip D).E i) = M.E i :=
    project_e p (M.pad K) (M.unital K) M.gone i
  have ha (a : Edge) : f ((strip D).X a) = M.X a :=
    project_a p (M.pad K) (M.unital K) M.gone a
  refine ⟨f,⟨he,ha Edge.plus,ha qplus,ha Edge.minus,ha qminus⟩,?_⟩
  rintro g ⟨ge,gu,gv,gp,gq⟩
  apply ext p _ _ (fun i => (ge i).trans (he i).symm)
  intro a
  rw [ha]
  cases a with
  | u₁ => rw [no_u₁ (missing D),map_zero];rfl
  | u₂ => rw [no_u₂ (missing D),map_zero];rfl
  | v₁ => rw [no_v₁ (missing D),map_zero];rfl
  | v₂ => rw [no_v₂ (missing D),map_zero];rfl
  | plus => exact gu
  | minus => exact gp
  | qplus => exact gv
  | qminus => exact gq

#print axioms components
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted

