import HigherReconstruction.D5GeoStableHom
import HigherReconstruction.FCBound

/-!
§5.2, Ext²: the two-step lifting relation. Only projectivity of the
middle terms is used. Nothing about self-injectivity or a regular base
is imposed.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
namespace ExtTwo
open FiniteQuotient.Recognition.Periodic
universe u
variable {R X Y Z P Q : Type u} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (l : Slice R Y P X) (r : Slice R Z Q Y)
set_option maxHeartbeats 300000

def Lifts (a : Module.End R X) (b : Module.End R Y) : Prop :=
  ∃ g : Module.End R P, l.p.comp g=a.comp l.p ∧ g.comp l.i=l.i.comp b

def Twice (a : Module.End R X) (z : Module.End R Z) : Prop :=
  ∃ b : Module.End R Y, Lifts l a b ∧ Lifts r b z

theorem lift [Module.Projective R P] (a : Module.End R X) : ∃ b, Lifts l a b := by
  obtain ⟨g,hg⟩ := Module.projective_lifting_property l.p (a.comp l.p) l.onto
  obtain ⟨b,hb⟩ := l.factor (g.comp l.i) (fun y => by
    rw [LinearMap.comp_apply,show l.p (g (l.i y))=a (l.p (l.i y)) from LinearMap.congr_fun hg _,
      l.zero,map_zero])
  exact ⟨b,g,hg,LinearMap.ext fun y => (hb y).symm⟩

theorem twice [Module.Projective R P] [Module.Projective R Q]
    (a : Module.End R X) : ∃ z, Twice l r a z := by
  obtain ⟨b,hb⟩ := lift l a
  obtain ⟨z,hz⟩ := lift r b
  exact ⟨z,b,hb,hz⟩

variable {l r} {a a' : Module.End R X} {b b' : Module.End R Y} {z z' : Module.End R Z}

theorem Lifts.linear (h : Lifts l a b) (c : R) : Lifts l (c • a) (c • b) := by
  obtain ⟨g,p,i⟩ := h
  exact ⟨c • g,by rw [LinearMap.comp_smul,p,LinearMap.smul_comp],
    by rw [LinearMap.smul_comp,i,LinearMap.comp_smul]⟩

theorem Lifts.plus (h : Lifts l a b) (h' : Lifts l a' b') : Lifts l (a+a') (b+b') := by
  obtain ⟨g,p,i⟩ := h
  obtain ⟨g',p',i'⟩ := h'
  exact ⟨g+g',by rw [LinearMap.comp_add,p,p',LinearMap.add_comp],
    by rw [LinearMap.add_comp,i,i',LinearMap.comp_add]⟩

theorem Lifts.minus (h : Lifts l a b) (h' : Lifts l a' b') : Lifts l (a-a') (b-b') := by
  obtain ⟨g,p,i⟩ := h
  obtain ⟨g',p',i'⟩ := h'
  exact ⟨g-g',by rw [LinearMap.comp_sub,p,p',LinearMap.sub_comp],
    by rw [LinearMap.sub_comp,i,i',LinearMap.comp_sub]⟩

theorem Lifts.compose (h : Lifts l a b) (h' : Lifts l a' b') :
    Lifts l (a.comp a') (b.comp b') := by
  obtain ⟨g,p,i⟩ := h
  obtain ⟨g',p',i'⟩ := h'
  exact ⟨g.comp g',
    by rw [←LinearMap.comp_assoc,p,LinearMap.comp_assoc,p',LinearMap.comp_assoc],
    by rw [LinearMap.comp_assoc,i',←LinearMap.comp_assoc,i,LinearMap.comp_assoc]⟩

theorem Twice.id : Twice l r LinearMap.id LinearMap.id :=
  ⟨LinearMap.id,⟨LinearMap.id,rfl,rfl⟩,⟨LinearMap.id,rfl,rfl⟩⟩

theorem Twice.linear (h : Twice l r a z) (c : R) : Twice l r (c • a) (c • z) := by
  obtain ⟨b,p,i⟩ := h
  exact ⟨_,p.linear c,i.linear c⟩

theorem Twice.plus (h : Twice l r a z) (h' : Twice l r a' z') : Twice l r (a+a') (z+z') := by
  obtain ⟨b,p,i⟩ := h
  obtain ⟨b',p',i'⟩ := h'
  exact ⟨_,p.plus p',i.plus i'⟩

theorem Twice.compose (h : Twice l r a z) (h' : Twice l r a' z') :
    Twice l r (a.comp a') (z.comp z') := by
  obtain ⟨b,p,i⟩ := h
  obtain ⟨b',p',i'⟩ := h'
  exact ⟨_,p.compose p',i.compose i'⟩


end ExtTwo
end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
