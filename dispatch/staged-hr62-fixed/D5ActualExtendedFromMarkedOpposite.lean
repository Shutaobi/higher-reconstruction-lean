import HigherReconstruction.GKExtended
import HigherReconstruction.D5GeoOppositeMoment

/-! The full affine D5 presentation, not only its finite corner,
can be read in the ordinary endomorphism algebra rather than its
opposite. Reverse both extending arrows along with every finite
arrow. This preserves the chosen vertex labels and the Cartan
parameter; it is not the separate spinor automorphism. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.Extended
open Edge MulOpposite
universe u
variable {R B : Type u} [CommRing R] [Ring B] [Algebra R B] {b : Weyl.Vec R}

def ofMarkedOpposite (D : Extended b Bᵐᵒᵖ) : Extended b B where
  E j := unop (D.E j)
  X a := unop (D.X (rev a))
  U := unop D.Z
  Z := unop D.U
  ortho j l := by
    apply op_injective
    change D.E l * D.E j = op (if j = l then unop (D.E j) else 0)
    by_cases h : j = l
    · subst l
      simpa using (D.ortho j j)
    · simp [h, Ne.symm h, D.ortho]
  source a := by
    apply op_injective
    change D.X (rev a) * D.E (some (src a)) = D.X (rev a)
    simpa only [rev_rev] using D.target (rev a)
  target a := by
    apply op_injective
    exact D.source (rev a)
  sourceU := by
    apply op_injective
    exact D.targetZ
  targetU := by
    apply op_injective
    exact D.sourceZ
  sourceZ := by
    apply op_injective
    exact D.targetU
  targetZ := by
    apply op_injective
    exact D.sourceU
  extra := by apply op_injective; exact D.extra
  first := by apply op_injective; exact D.first
  second := by apply op_injective; exact D.second
  fork := by apply op_injective; exact D.fork
  pos := by apply op_injective; exact D.pos
  neg := by apply op_injective; exact D.neg
  one := by apply op_injective; exact D.one

theorem ofMarkedOpposite_reads_vertex (D : Extended b Bᵐᵒᵖ) (j : Option V) :
    (D.ofMarkedOpposite).E j = unop (D.E j) := rfl

theorem ofMarkedOpposite_reads_arrows (D : Extended b Bᵐᵒᵖ) (a : Edge) :
    (D.ofMarkedOpposite).X a = unop (D.X (rev a)) ∧
    (D.ofMarkedOpposite).U = unop D.Z ∧ (D.ofMarkedOpposite).Z = unop D.U :=
  ⟨rfl, rfl, rfl⟩

#print axioms ofMarkedOpposite
#print axioms ofMarkedOpposite_reads_vertex
#print axioms ofMarkedOpposite_reads_arrows
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.Extended
end
