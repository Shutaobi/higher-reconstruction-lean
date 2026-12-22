import HigherReconstruction.HHPeriodCommon
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# k-linearity of an exact functor and of its descent

The graded Hom framework so far was additive. Here k acts on the
actual ambient Hom groups and stabilizes each weight. Linearity on
all morphisms follows already from preserving scalar identities.
This lets us recover k-linearity of the descended functor rather than
assuming it separately as part of Verdier descent.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat

class Enriched (k : Type u) [Field k] {O : Type v} (C : Cat.{u} O) where
  [scalar (X Y : O) : Module k (C.Hom X Y)]
  weight {X Y : O} {i : ℤ} (r : k) {a : C.Hom X Y} :
    a ∈ C.W X Y i → r • a ∈ C.W X Y i
  smul_left {X Y Z : O} (r : k) (a : C.Hom X Y) (b : C.Hom Y Z) :
    C.mul (r • a) b = r • C.mul a b
  smul_right {X Y Z : O} (r : k) (a : C.Hom X Y) (b : C.Hom Y Z) :
    C.mul a (r • b) = r • C.mul a b

attribute [instance] Enriched.scalar

open Enriched

variable {O : Type v} (C : Cat.{u} O) {X Y Z T : O}
variable (k : Type u) [Field k] [Enriched k C]

def space (X Y : O) (i : ℤ) : Submodule k (C.Hom X Y) where
  toAddSubmonoid := (C.W X Y i).toAddSubmonoid
  smul_mem' r _ h := weight r h

def FiniteEnd (X : O) : Prop := FiniteDimensional k (C.space k X X 0)

end Cat

namespace Cat.Functor
open Enriched
variable {O : Type v} {U : Type w} {C : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  (F : Functor C D f) {X Y Z T : O}

def KLinear (k : Type u) [Field k] [Enriched k C] [Enriched k D] : Prop :=
  ∀ {X Y : O} (r : k) (a : C.Hom X Y), F.map (r • a) = r • F.map a

variable {k : Type u} [Field k] [Enriched k C] [Enriched k D]
theorem linear_iff :
    F.KLinear k ↔ ∀ (r : k) (X : O), F.map (r • C.one X) = r • D.one (f X) := by
  constructor
  · exact fun h r X => (h r _).trans (congrArg (r • ·) (F.one X))
  intro h X Y r a
  calc
    F.map (r • a) = F.map (C.mul (r • C.one X) a) := by rw [smul_left,C.one_mul]
    _ = r • F.map a := by rw [F.mul,h,smul_left,D.one_mul]

variable {F} {I : Type z} {K : Cat.{u} I} {g : U → I} {J : Functor D K g} [Enriched k K]

theorem KLinear.follow (a : F.KLinear k) (b : J.KLinear k) : (F.follow J).KLinear k := by
  intro X Y r c
  rw [follow_map,a,b,follow_map]

theorem KLinear.descend {V : Cat.{u} O} [Enriched k V] {q : Functor C V id}
    {G : Functor V D f} (a : F.KLinear k) (b : q.KLinear k)
    (d : Factors q F G) : G.KLinear k := by
  apply (G.linear_iff).mpr
  intro r X
  have h := d (r • C.one X)
  rw [(q.linear_iff).mp b,(F.linear_iff).mp a] at h
  exact h

end Cat.Functor

end HigherReconstruction.Periodic
