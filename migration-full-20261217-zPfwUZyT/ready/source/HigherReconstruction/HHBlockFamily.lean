import HigherReconstruction.HHBlockBound

/-!
# Existence of a finite exhaustive family of inequivalent bimodules

A family of largest cardinality exists by the finite bound. If any
isomorphism class is missing, adjoin it on the new point of Option.
This also covers the zero ring (the family can be empty).
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Block
open Module MulOpposite
open scoped TensorProduct Pointwise

universe u
variable {k C R B : Type u} [Field k] [CommRing C] [Algebra k C]
  [Ring R] [Algebra k R] [Algebra C R] [IsScalarTower k C R]
  [Ring B] [Algebra k B]
  (I : Ideal C) (hI : I ≤ Ideal.jacobson ⊥) (eig : EigenInput k)


structure Rep (k R : Type u) [Field k] [Ring R] [Algebra k R] where
  carrier : Type u
  [add : AddCommGroup carrier]
  [scalar : Module k carrier]
  [action : Module (Env k R) carrier]
  [tower : IsScalarTower k (Env k R) carrier]
  [finite : FiniteDimensional k carrier]
  [simple : IsSimpleModule (Env k R) carrier]

attribute [instance] Rep.add Rep.scalar Rep.action Rep.tower Rep.finite Rep.simple

variable {ι : Type u} (F : ι → Rep k R)

def Distinct : Prop :=
  ∀ i j, i ≠ j → ¬ Nonempty ((F i).carrier ≃ₗ[Env k R] (F j).carrier)

def Exhaustive : Prop :=
  ∀ Y : Rep k R, ∃ i, Nonempty (Y.carrier ≃ₗ[Env k R] (F i).carrier)

def adjoin (Y : Rep k R) : Option ι → Rep k R
  | none => Y
  | some i => F i

theorem extend (d : Distinct F) (Y : Rep k R)
    (h : ∀ i, ¬ Nonempty (Y.carrier ≃ₗ[Env k R] (F i).carrier)) :
    Distinct (adjoin F Y) := by
  rintro (_|i) (_|j) ne ⟨e⟩
  · exact ne rfl
  · exact h j ⟨e⟩
  · exact h i ⟨e.symm⟩
  · exact d i j (fun p => ne (congrArg some p)) ⟨e⟩

def attained (k R : Type u) [Field k] [Ring R] [Algebra k R] (n : ℕ) : Prop :=
  ∃ (ι : Type u) (inst : Fintype ι) (F : ι → Rep k R), @Fintype.card ι inst = n ∧ Distinct F

theorem empty (k R : Type u) [Field k] [Ring R] [Algebra k R] : attained k R 0 := by
  refine ⟨ULift.{u} Empty,inferInstance,fun i => i.down.elim,by simp,?_⟩
  exact fun i => i.down.elim

include eig hI in
theorem exists_family [IsNoetherianRing C] [Module.Finite C R] [FiniteDimensional k (C ⧸ I)] :
    ∃ (ι : Type u) (_ : Fintype ι) (G : ι → Rep k R), Distinct G ∧ Exhaustive G := by
  classical
  let n := finrank k (Box k R I)
  let d := Nat.findGreatest (attained k R) n
  have h : attained k R d := by
    by_cases he : d = 0
    · exact he.symm ▸ empty k R
    · exact Nat.findGreatest_of_ne_zero rfl he
  obtain ⟨J,f,G,hg,hd⟩ := h
  letI := f
  refine ⟨J,f,G,hd,?_⟩
  intro Y
  by_contra hx
  have h' := extend G hd Y (fun i hi => hx ⟨i,hi⟩)
  have b : Fintype.card (Option J) ≤ n :=
    bound (R:=R) I hI eig (fun i => (adjoin G Y i).carrier) h'
  have big : d < Fintype.card (Option J) := by rw [Fintype.card_option,hg]; omega
  exact Nat.findGreatest_is_greatest big b ⟨Option J,inferInstance,adjoin G Y,rfl,h'⟩

end HigherReconstruction.HHPrimitive.Block
