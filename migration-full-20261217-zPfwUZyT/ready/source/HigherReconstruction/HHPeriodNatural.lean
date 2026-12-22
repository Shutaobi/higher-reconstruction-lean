import HigherReconstruction.HHPeriodFiniteCut

/-!
# Changing representatives by a natural isomorphism

A dg roof need only represent its given action on H* up to a natural
isomorphism. We will use this to avoid requiring chosen representatives
of objects to agree literally at both ends of a span.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
variable {O : Type v} {U : Type w} {C V : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  {X Y Z T Q : O} {q : Functor C V id} {F : Functor C D f} {G : Functor V D f}

variable {g : O → U} {J : Functor C D g}

structure Natural (F : Functor C D f) (J : Functor C D g) where
  iso (X : O) : D.Iso (f X) (g X) 0
  square {X Y : O} (a : C.Hom X Y) :
    D.mul (F.map a) (iso Y).hom = D.mul (iso X).hom (J.map a)

namespace Natural
variable (n : Natural F J)

def symm : Natural J F where
  iso X := ⟨(n.iso X).inv,(n.iso X).hom,by simpa using (n.iso X).cog,
    by simpa using (n.iso X).grade,(n.iso X).right,(n.iso X).left⟩
  square := by
    intro X Y a
    change D.mul (J.map a) (n.iso Y).inv = D.mul (n.iso X).inv (F.map a)
    apply (n.iso X).cancel
    rw [← D.assoc,← n.square,D.assoc,(n.iso Y).left,D.mul_one,
      ← D.assoc,(n.iso X).left,D.one_mul]

include n

theorem fullyFaithful (h : F.FullyFaithful) : J.FullyFaithful := by
  intro X Y i
  constructor
  · apply (inj_iff _).mpr
    intro a ha
    have z : J.map a.val = 0 := congrArg Subtype.val ha
    have t : F.map a.val = 0 := (n.iso Y).post_zero (by rw [n.square,z,D.mul_zero])
    exact Subtype.ext (F.faithful_at (h X Y i).injective a.property t)
  · intro a
    have t := D.mul_mem' (D.mul_mem (n.iso X).grade a.property) (n.iso Y).cog
      (show 0+i + -(0:ℤ)=i by omega)
    obtain ⟨b,hb,eb⟩ := F.full_at (h X Y i).surjective t
    refine ⟨⟨b,hb⟩,Subtype.ext ?_⟩
    change J.map b = a.val
    apply (n.iso X).cancel
    rw [← n.square,eb,D.assoc,(n.iso Y).right,D.mul_one]

theorem equivalence (h : F.Equivalence) : J.Equivalence := by
  refine ⟨n.fullyFaithful h.1,?_⟩
  intro Z
  obtain ⟨X,⟨a⟩⟩ := h.2 Z
  exact ⟨X,⟨(n.iso X).symm.comp a (by omega)⟩⟩

theorem linear {k : Type u} [Field k] [Enriched k C] [Enriched k D]
    (h : F.KLinear k) : J.KLinear k := by
  apply J.linear_iff.mpr
  intro r X
  apply (n.iso X).cancel
  rw [← n.square,(F.linear_iff).mp h,Enriched.smul_left,Enriched.smul_right,D.mul_one,D.one_mul]

end Natural
end Cat

end HigherReconstruction.Periodic
