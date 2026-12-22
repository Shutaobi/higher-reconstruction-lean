import HigherReconstruction.GAIdeal

/-!
# Universal quotient at the bivalent vertex, numbered 2 in the paper and 1 in Fin 5
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted
open Edge
universe u
variable {K B : Type u} [Field K] [Ring B] [Algebra K B]


abbrev Undeformed (K B : Type u) [Field K] [Ring B] [Algebra K B] :=
  Diagram (0 : Weyl.Vec K) B

variable (D : Undeformed K B)

abbrev Q := RingAt K (D.E 1)
abbrev q : B →ₐ[K] Q D := out K (D.E 1)

def strip : Undeformed K (Q D) := under D (q D)

theorem missing : (strip D).E 1 = 0 := kill K (D.E 1)

theorem full (p : Presented D) : Full (strip D) := full_under _ _ p.one

variable {D} (p : Presented D)
  {T : Type u} [Ring T] [Algebra K T]
  (H : Undeformed K T) (h : Full H) (z : H.E 1 = 0)

def project : Q D →ₐ[K] T :=
  Ideal.Quotient.liftₐ _ (p.lift H h)
    (annihilate _ ((p.lift_e H h 1).trans z))

theorem project_e (i : V) : project p H h z ((strip D).E i) = H.E i :=
  p.lift_e H h i

theorem project_a (a : Edge) : project p H h z ((strip D).X a) = H.X a :=
  p.lift_a H h a

include p in
theorem ext (f g : Q D →ₐ[K] T)
    (he : ∀ i, f ((strip D).E i) = g ((strip D).E i))
    (ha : ∀ a, f ((strip D).X a) = g ((strip D).X a)) : f = g := by
  have u := p.ext (f.comp (q D)) (g.comp (q D)) he ha
  apply AlgHom.ext
  intro y
  obtain ⟨x,rfl⟩ := right_onto K (D.E 1) y
  exact DFunLike.congr_fun u x

include p h z in
theorem universal : ∃! f : Q D →ₐ[K] T,
    (∀ i, f ((strip D).E i) = H.E i) ∧ (∀ a, f ((strip D).X a) = H.X a) := by
  refine ⟨project p H h z,⟨project_e _ _ _ _,project_a _ _ _ _⟩,?_⟩
  rintro f ⟨he,ha⟩
  exact ext p _ _ (fun i => (he i).trans (project_e p H h z i).symm)
    (fun a => (ha a).trans (project_a p H h z a).symm)

#print axioms universal
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted

