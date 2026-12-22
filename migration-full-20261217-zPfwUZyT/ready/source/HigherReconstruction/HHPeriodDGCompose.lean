import HigherReconstruction.HHPeriodDGRoof

/-!
# Composition with strict dg extension of scalars

We can compose a roof with an actual strict dg functor directly. This
avoids a calculus-of-fractions hypothesis for composing two quasi-functors.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
open HigherReconstruction.HHBarMap.DGSide HigherReconstruction.BarCoderivation
variable {k : Type u} [Field k] {O : Type v} {C : Cat.{u} O} [Enriched k C]
variable {U : Type w} {D : Cat.{u} U} [Enriched k D]
  {f : O → U} {F : Functor C D f} {B : DG k C} {B' : DG k D}
variable {I : Type z} {K : Cat.{u} I} [Enriched k K] {g : U → I}
  {G : Functor D K g} {B'' : DG k K}

def ident (C : Cat.{u} O) : Functor C C id where
  map := AddMonoidHom.id _
  grade h := h
  one _ := rfl
  mul _ _ := rfl
  tri h := h

theorem ident_equivalence (C : Cat.{u} O) : C.ident.Equivalence :=
  ⟨fun _ _ _ => Function.bijective_id,fun X => ⟨X,⟨Iso.refl C X⟩⟩⟩

namespace Chains.Map
variable {X : Chains k O} {Y : Chains k U} {Z : Chains k I}

def ident (X : Chains k O) : Map X X id where
  raw := X.raw.ident
  linear _ _ := rfl
  chain _ := rfl

theorem ident_onH (X : Chains k O) (A B : O) (i : ℤ) (x : X.H A B i) :
    (ident X).onH A B i x = x := by
  obtain ⟨a,rfl⟩ := (At.boundaries (X.raw.space k A B) (X.d A B) i).mkQ_surjective x
  rfl

def follow (a : Map X Y f) (b : Map Y Z g) : Map X Z (g ∘ f) where
  raw := a.raw.follow b.raw
  linear := Functor.KLinear.follow a.linear b.linear
  chain x := (congrArg b.raw.map (a.chain x)).trans (b.chain _)

theorem follow_onH (a : Map X Y f) (b : Map Y Z g) (A B : O) (i : ℤ) (x : X.H A B i) :
    (a.follow b).onH A B i x = b.onH (f A) (f B) i (a.onH A B i x) := by
  obtain ⟨w,rfl⟩ := (At.boundaries (X.raw.space k A B) (X.d A B) i).mkQ_surjective x
  rfl

end Chains.Map

namespace DG
namespace Strict

def ident (B : DG k C) : Strict B B C.ident where
  actual := Chains.Map.ident B.chain
  square X Y i a := by rw [Chains.Map.ident_onH];rfl

def follow (a : Strict B B' F) (b : Strict B' B'' G) :
    Strict B B'' (F.follow G) where
  actual := a.actual.follow b.actual
  square X Y i x := by
    rw [Functor.follow_map,a.square,Chains.Map.follow_onH]
    exact b.square _ _ _ _

def roof (a : Strict B B' F) : Roof B B' F where
  M := O
  S := C
  middle := B
  leftObj := id
  rightObj := f
  left := C.ident
  right := F
  p := ident B
  t := a
  left_qi := (ident B).quasi_iff.mpr C.ident_equivalence
  agree := {
    iso := fun X => Iso.refl D (f X)
    square := by
      intro X Y x
      change D.mul (F.map x) (D.one _) = D.mul (D.one _) (F.map x)
      rw [D.mul_one,D.one_mul] }

end Strict

def Roof.follow (r : Roof B B' F) (a : Strict B' B'' G) :
    Roof B B'' (F.follow G) where
  M := r.M
  S := r.S
  middle := r.middle
  leftObj := r.leftObj
  rightObj := g ∘ r.rightObj
  left := r.left
  right := r.right.follow G
  p := r.p
  t := r.t.follow a
  left_qi := r.left_qi
  agree := {
    iso := fun X => G.iso (r.agree.iso X)
    square := by
      intro X Y x
      exact (G.mul _ _).symm.trans
        ((congrArg G.map (r.agree.square x)).trans (G.mul _ _)) }

end DG
end Cat

end HigherReconstruction.Periodic
