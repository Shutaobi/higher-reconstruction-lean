import HigherReconstruction.FQHom
import HigherReconstruction.FQKill
import HigherReconstruction.FQUnique

/-!
# The universal property of the closed moment quotient on parameter jets
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Vanish
universe u v
variable {R : Type u} [CommRing R] {S : Type v} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} {I : Ideal R}



variable (D : Diagram b S) (oneD : Full D) (hb : ∀ i, b i ∈ I)
    {n : ℕ} (hz : ∀ r ∈ I^n, algebraMap R S r = 0)

def realize : A I b →ₐ[R] S :=
  let h := halt_of_zero D hb n hz
  Ideal.Quotient.liftₐ _ (evaluate D oneD h)
    (kill_closed D _ (eval_e D oneD h) (eval_arrow D oneD h) hb hz)

include oneD hb hz

theorem realize_π (x : Paths R) :
    realize D oneD hb hz (π I b x) = evaluate D oneD (halt_of_zero D hb n hz) x :=
  rfl

theorem realize_vtx (i : V) : realize D oneD hb hz (vtx I b i) = D.E i :=
  eval_e D oneD (halt_of_zero D hb n hz) i

theorem realize_arr (a : Edge) : realize D oneD hb hz (arr I b a) = D.X a :=
  eval_arrow D oneD (halt_of_zero D hb n hz) a

theorem universal :
    ∃! f : A I b →ₐ[R] S, (∀ i, f (vtx I b i) = D.E i) ∧
                            (∀ a, f (arr I b a) = D.X a) := by
  refine ⟨realize D oneD hb hz,⟨realize_vtx D oneD hb hz,realize_arr D oneD hb hz⟩,?_⟩
  rintro f ⟨fe,fa⟩
  exact unique_quot D f _ (fun i => (fe i).trans (realize_vtx D oneD hb hz i).symm)
    fa (realize_arr D oneD hb hz) (halt_of_zero D hb n hz)

#print axioms realize
#print axioms universal
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

