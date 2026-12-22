import HigherReconstruction.HHPeriodDG

/-!
# Strict dg functors and the H* criterion

Maps are linear on the literal Hom complexes, preserve units and
composition and intertwine differentials. Their induced map on the
actual cycle/boundary quotient is compared to the graded functor
at every object pair. Quasi-equivalence is not a property declared
of that functor in advance.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
open HigherReconstruction.HHBarMap.DGSide HigherReconstruction.BarCoderivation
variable {k : Type u} [Field k] {O : Type v} {C : Cat.{u} O} [Enriched k C]
variable {U : Type w} {D : Cat.{u} U} [Enriched k D]
  {f : O → U} {F : Functor C D f} {B : DG k C} {B' : DG k D}

namespace Chains

structure Map (A : Chains k O) (L : Chains k U) (f : O → U) where
  raw : Functor A.raw L.raw f
  linear : raw.KLinear k
  chain {X Y : O} (a : A.raw.Hom X Y) :
    raw.map (A.d X Y a) = L.d (f X) (f Y) (raw.map a)

namespace Map
variable {A : Chains k O} {L : Chains k U} (t : Map A L f)

def hom (X Y : O) : A.raw.Hom X Y →ₗ[k] L.raw.Hom (f X) (f Y) where
  toFun := t.raw.map
  map_add' x y := map_add _ x y
  map_smul' r a := t.linear r a

def cycles (X Y : O) (i : ℤ) : A.Cy X Y i →ₗ[k] L.Cy (f X) (f Y) i :=
  (t.hom X Y).restrict (by
    intro a ha
    have da : A.d X Y a = 0 := ha.2
    refine ⟨t.raw.grade (show a ∈ A.raw.W X Y i from ha.1),?_⟩
    change L.d (f X) (f Y) (t.raw.map a) = 0
    rw [← t.chain,da,map_zero])

def onH (X Y : O) (i : ℤ) : A.H X Y i →ₗ[k] L.H (f X) (f Y) i :=
  (At.boundaries (A.raw.space k X Y) (A.d X Y) i).mapQ _ (t.cycles X Y i) (by
    rintro a ⟨x,hx,e⟩
    have p : x ∈ A.raw.W X Y (i-1) := hx
    exact ⟨t.raw.map x,t.raw.grade p,(t.chain x).symm.trans (congrArg t.raw.map e)⟩)

theorem onH_cls (X Y : O) (i : ℤ) (a : A.Cy X Y i) :
    t.onH X Y i (A.cls X Y i a) = L.cls (f X) (f Y) i (t.cycles X Y i a) := rfl

def restrict {P : O → Prop} {R : U → Prop} (h : ∀ X, P X ↔ R (f X)) :
    Map (A.full P) (L.full R) (Functor.restrictedObj f h) where
  raw := t.raw.restrict h
  linear := Functor.KLinear.restrict t.linear h
  chain x := t.chain x

end Map
end Chains

namespace DG

structure Strict (B : DG k C) (B' : DG k D) (F : Functor C D f) where
  actual : Chains.Map B.chain B'.chain f
  square (X Y : O) (i : ℤ) (a : B.chain.H X Y i) :
    F.map (B.cohom X Y i a).val = (B'.cohom (f X) (f Y) i (actual.onH X Y i a)).val

namespace Strict
variable (t : Strict B B' F)

def restrict {P : O → Prop} {R : U → Prop} (h : ∀ X, P X ↔ R (f X)) :
    Strict (B.full P) (B'.full R) (F.restrict h) where
  actual := t.actual.restrict h
  square X Y := t.square X.val Y.val

include t in
theorem linear : F.KLinear k := by
  apply (F.linear_iff).mpr
  intro r X
  have z := t.square X X 0 (r • B.chain.cls X X 0 (B.chain.one X))
  rw [map_smul,map_smul,map_smul] at z
  change F.map (r • (B.cohom X X 0 _).val) =
    r • (B'.cohom (f X) (f X) 0 (t.actual.onH X X 0 _)).val at z
  rw [← t.square,B.one,F.one] at z
  exact z

def Quasi : Prop :=
  (∀ (X Y : O) (i : ℤ), Function.Bijective (t.actual.onH X Y i)) ∧
  ∀ Z, Functor.InImage D f Z

theorem bijective_iff (X Y : O) (i : ℤ) :
    Function.Bijective (t.actual.onH X Y i) ↔ Function.Bijective (F.atDeg X Y i) := by
  have h : ⇑(F.onSpace t.linear X Y i) ∘ ⇑(B.cohom X Y i) =
      ⇑(B'.cohom (f X) (f Y) i) ∘ ⇑(t.actual.onH X Y i) :=
    funext fun a => Subtype.ext (t.square X Y i a)
  constructor
  · intro p
    have z := (B'.cohom (f X) (f Y) i).bijective.comp p
    rw [← h] at z
    change Function.Bijective (F.onSpace t.linear X Y i)
    constructor
    · intro x y eq
      obtain ⟨x,rfl⟩ := (B.cohom X Y i).surjective x
      obtain ⟨y,rfl⟩ := (B.cohom X Y i).surjective y
      exact congrArg (B.cohom X Y i) (z.injective eq)
    · intro x
      obtain ⟨y,hy⟩ := z.surjective x
      exact ⟨B.cohom X Y i y,hy⟩
  · intro p
    change Function.Bijective (F.onSpace t.linear X Y i) at p
    have z := p.comp (B.cohom X Y i).bijective
    rw [h] at z
    exact (Function.Bijective.of_comp_iff' (B'.cohom (f X) (f Y) i).bijective _).mp z

theorem quasi_iff : t.Quasi ↔ F.Equivalence :=
  ⟨fun h => ⟨fun X Y i => (t.bijective_iff X Y i).mp (h.1 X Y i),h.2⟩,
   fun h => ⟨fun X Y i => (t.bijective_iff X Y i).mpr (h.1 X Y i),h.2⟩⟩

end Strict
end DG
end Cat

end HigherReconstruction.Periodic
