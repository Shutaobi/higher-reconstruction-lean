import HigherReconstruction.D5GeoCechPositive

/-! Additive descent on the existing native cycle quotient. This leaf
does not unfold an ordered geometric cochain type. The two scalar
rings may differ; the fixed map of cycles is additive. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech

variable {R S X Y Z X' Y' Z' : Type*} [CommRing R] [CommRing S]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup Z']
  [Module R X] [Module R Y] [Module R Z]
  [Module S X'] [Module S Y'] [Module S Z']

abbrev actualCohBoundaries (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) :
    Submodule R (LinearMap.ker g) :=
  (LinearMap.range f).comap (LinearMap.ker g).subtype

def actualCohAdd (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) : Add (Coh f g) := inferInstance

variable (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
  (f' : X' →ₗ[S] Y') (g' : Y' →ₗ[S] Z')
  (e : LinearMap.ker g ≃+ LinearMap.ker g')
  (rel : ∀ x y : LinearMap.ker g,
    (actualCohBoundaries f g).quotientRel x y ↔
      (actualCohBoundaries f' g').quotientRel (e x) (e y))

def actualCohAddEquivOfCycles :
    @AddEquiv (Coh f g) (Coh f' g') (actualCohAdd f g) (actualCohAdd f' g') := by
  let P := actualCohBoundaries f g
  let Q := actualCohBoundaries f' g'
  let F : Coh f g ≃ Coh f' g' :=
    @Quotient.congr _ _ (Submodule.quotientRel P) (Submodule.quotientRel Q) e.toEquiv rel
  have read (x : LinearMap.ker g) :
      F (Submodule.Quotient.mk (p := P) x) = Submodule.Quotient.mk (p := Q) (e x) := rfl
  refine { F with map_add' := ?_ }
  intro x y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective P y
  calc
    _ = F (Submodule.Quotient.mk (p := P) (x + y)) := rfl
    _ = Submodule.Quotient.mk (p := Q) (e (x + y)) := read (x + y)
    _ = Submodule.Quotient.mk (p := Q) (e x + e y) :=
      congrArg (Submodule.Quotient.mk (p := Q)) (e.map_add x y)
    _ = Submodule.Quotient.mk (p := Q) (e x) + Submodule.Quotient.mk (p := Q) (e y) := rfl
    _ = _ := congrArg₂ (· + ·) (read x).symm (read y).symm

theorem actualCohAddEquivOfCycles_mk (x : LinearMap.ker g) :
    actualCohAddEquivOfCycles f g f' g' e rel
        (Submodule.Quotient.mk (p := actualCohBoundaries f g) x) =
      Submodule.Quotient.mk (p := actualCohBoundaries f' g') (e x) := rfl

#print axioms actualCohAdd
#print axioms actualCohAddEquivOfCycles
#print axioms actualCohAddEquivOfCycles_mk
end HigherReconstruction.D5Contact.Formal.Geometry.Cech
end
