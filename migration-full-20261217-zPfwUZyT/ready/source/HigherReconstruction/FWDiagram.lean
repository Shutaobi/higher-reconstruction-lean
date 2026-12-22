import HigherReconstruction.FWQuad

/-!
# The undeformed moment relation acts on the actual associated graded
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Length
open Edge Vanish
universe u
variable {R B : Type u} [CommRing R] [Ring B] [Algebra R B] {b : Weyl.Vec R} (D : Diagram b B)


theorem orthogonal (i j : V) :
    vertex D i * vertex D j = if i = j then vertex D i else 0 := by
  apply LinearMap.ext
  intro u
  obtain ⟨x,rfl⟩ := (previous D).mkQ_surjective u
  change cls D (stay D i (stay D j x)) = _
  split
  · next h =>
    change _ = cls D (stay D i x)
    apply congrArg (cls D)
    funext n
    apply Subtype.ext
    change D.E i * (D.E j * (x n : B)) = D.E i * _
    rw [←mul_assoc,D.ortho,if_pos h]
  · next h =>
    rw [LinearMap.zero_apply,←map_zero (cls D)]
    apply congrArg (cls D)
    funext n
    apply Subtype.ext
    change D.E i * (D.E j * (x n : B)) = 0
    rw [←mul_assoc,D.ortho,if_neg h,zero_mul]

theorem start (a : Edge) : vertex D (src a) * arrow D a = arrow D a := by
  apply LinearMap.ext
  intro u
  obtain ⟨x,rfl⟩ := (previous D).mkQ_surjective u
  change cls D (stay D (src a) (rise D a x)) = cls D (rise D a x)
  apply congrArg (cls D)
  funext n
  apply Subtype.ext
  cases n with
  | zero => exact mul_zero _
  | succ n =>
    change D.E (src a) * (D.X a * (x n : B)) = D.X a * (x n : B)
    rw [←mul_assoc,D.source]

theorem stop (a : Edge) : arrow D a * vertex D (src (rev a)) = arrow D a := by
  apply LinearMap.ext
  intro u
  obtain ⟨x,rfl⟩ := (previous D).mkQ_surjective u
  change cls D (rise D a (stay D (src (rev a)) x)) = cls D (rise D a x)
  apply congrArg (cls D)
  funext n
  apply Subtype.ext
  cases n with
  | zero => rfl
  | succ n =>
    change D.X a * (D.E (src (rev a)) * (x n : B)) = D.X a * (x n : B)
    rw [←mul_assoc,D.target]

def leading : Diagram (0 : Weyl.Vec R) (Module.End R (Gr D)) where
  E := vertex D
  X := arrow D
  ortho := orthogonal D
  source := start D
  target := stop D
  first := by simp only [Pi.zero_apply,sub_zero,zero_smul];exact (pair D _ _).lower D.first
  second := by
    simp only [Pi.zero_apply,sub_zero,zero_smul]
    exact ((pair D _ _).sub (pair D _ _)).lower D.second
  fork := by
    simp only [Pi.zero_apply,sub_zero,zero_smul]
    exact (((pair D _ _).add (pair D _ _)).sub (pair D _ _)).lower D.fork
  pos := by simp only [Pi.zero_apply,sub_zero,neg_zero,zero_smul];exact (pair D _ _).lower D.pos
  neg := by simp only [Pi.zero_apply,add_zero,neg_zero,zero_smul];exact (pair D _ _).lower D.neg

#print axioms leading
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Length

