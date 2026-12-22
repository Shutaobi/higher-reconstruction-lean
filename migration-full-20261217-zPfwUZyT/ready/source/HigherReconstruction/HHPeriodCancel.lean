import HigherReconstruction.HHPeriodNatural

/-!
# Cancel an equivalence on the source

This direction extracts the H* equivalence and linearity of a represented
quasi-functor from a roof whose two legs are actual quasi-equivalences.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat.Functor
variable {O : Type v} {U : Type w} {C : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  (F : Functor C D f) {X Y Z T : O}

variable {F}
variable {I : Type z} {K : Cat.{u} I} {g : U → I} {J : Functor D K g}

theorem Equivalence.cancel (e : F.Equivalence) (h : (F.follow J).Equivalence) :
    J.Equivalence := by
  have base (X Y : O) : J.Comparison true (f X) (f Y) := by
    apply Range.everywhere.mpr
    intro i
    have w : Function.Bijective (J.atDeg (f X) (f Y) i ∘ F.atDeg X Y i) := h.1 X Y i
    constructor
    · intro x y xy
      obtain ⟨x,rfl⟩ := (e.1 X Y i).surjective x
      obtain ⟨y,rfl⟩ := (e.1 X Y i).surjective y
      exact congrArg (F.atDeg X Y i) (w.injective xy)
    · intro z
      obtain ⟨x,hx⟩ := w.surjective z
      exact ⟨F.atDeg X Y i x,hx⟩
  constructor
  · intro A B
    obtain ⟨X,⟨x⟩⟩ := e.2 A
    obtain ⟨Y,⟨y⟩⟩ := e.2 B
    have t : J.Comparison true (f X) B := (J.target_thick true (f X)).split
      y.symm.grade y.symm.cog y.symm.left (base X Y)
    have w : J.Comparison true A B := (J.source_thick true B).split
      x.symm.grade x.symm.cog x.symm.left t
    exact Range.everywhere.mp w
  · intro Z
    obtain ⟨X,u⟩ := h.2 Z
    exact ⟨f X,u⟩

theorem Equivalence.linear_cancel {k : Type u} [Field k]
    [Enriched k C] [Enriched k D] [Enriched k K]
    (e : F.Equivalence) (a : F.KLinear k) (h : (F.follow J).KLinear k) : J.KLinear k := by
  apply J.linear_iff.mpr
  intro r A
  obtain ⟨X,⟨x⟩⟩ := e.2 A
  have m : J.map (r • D.one (f X)) = r • K.one (g (f X)) := by
    have t := ((F.follow J).linear_iff).mp h r X
    rw [follow_map,(F.linear_iff).mp a] at t
    exact t
  have l : D.mul (D.mul x.inv (r • D.one (f X))) x.hom = r • D.one A := by
    rw [Enriched.smul_right,D.mul_one,Enriched.smul_left,x.right]
  rw [← l,J.mul,J.mul,m,Enriched.smul_right,K.mul_one,Enriched.smul_left,← J.mul,x.right,J.one]

end Cat.Functor

end HigherReconstruction.Periodic
