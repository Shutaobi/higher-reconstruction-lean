import HigherReconstruction.GKExtended
import Mathlib.Algebra.Algebra.Basic

/-! Regard the very same affine doubled diagram over a new scalar
ring. Only the algebra action is restricted; the six vertices, all
paired arrows, and the relation signs are not changed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.Extended

universe u
variable {R S T : Type u} [CommRing R] [CommRing S] [Ring T] [Algebra R T]
variable (f : S →+* R) {b : Weyl.Vec R} (D : Extended b T) (c : Weyl.Vec S)

private theorem restrictCartan_smul (s : S) (x : T) :
    letI : Algebra S T := Algebra.compHom T f
    s • x = f s • x := by
  letI : Algebra S T := Algebra.compHom T f
  simp only [Algebra.smul_def] <;> rfl

def scalarRestrictionOnCartan (h : ∀ j, f (c j) = b j) :
    letI : Algebra S T := Algebra.compHom T f
    Extended c T := by
  letI : Algebra S T := Algebra.compHom T f
  exact
    { E := D.E
      X := D.X
      U := D.U
      Z := D.Z
      ortho := D.ortho
      source := D.source
      target := D.target
      sourceU := D.sourceU
      targetU := D.targetU
      sourceZ := D.sourceZ
      targetZ := D.targetZ
      extra := by simpa only [restrictCartan_smul f, map_neg, map_add, h] using D.extra
      first := by simpa only [restrictCartan_smul f, map_sub, h] using D.first
      second := by simpa only [restrictCartan_smul f, map_sub, h] using D.second
      fork := by simpa only [restrictCartan_smul f, map_sub, h] using D.fork
      pos := by simpa only [restrictCartan_smul f, map_neg, map_sub, h] using D.pos
      neg := by simpa only [restrictCartan_smul f, map_neg, map_add, h] using D.neg
      one := D.one }

theorem scalarRestrictionOnCartan_marks (h : ∀ j, f (c j) = b j) :
    letI : Algebra S T := Algebra.compHom T f
    let H := scalarRestrictionOnCartan f D c h
    (∀ i, H.E i = D.E i) ∧ (∀ a, H.X a = D.X a) ∧ H.U = D.U ∧ H.Z = D.Z :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩

#print axioms scalarRestrictionOnCartan
#print axioms scalarRestrictionOnCartan_marks
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.Extended
end
