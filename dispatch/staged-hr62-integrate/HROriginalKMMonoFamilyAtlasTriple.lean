import HROriginalKMMonoFamilyAtlas

/-! The original overlap triple is an actual Scheme pullback. Its
rotation is reconstructed only from the chosen pair pullbacks
over the common ambient, with all three chart projections checked. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMonoFamilyAtlas
universe u v
variable {I : Type v} {A : Scheme.{u}} (D : MonoFamilyAtlas I A)

attribute [local instance] MonoFamilyAtlas.left_open

abbrev MonoFamilyAtlas.Triple (a b c : I) := pullback (D.left a b) (D.left a c)

def MonoFamilyAtlas.readZero (a b c : I) : D.Triple a b c ⟶ D.U a :=
  pullback.fst (D.left a b) (D.left a c) ≫ D.left a b

def MonoFamilyAtlas.readOne (a b c : I) : D.Triple a b c ⟶ D.U b :=
  pullback.fst (D.left a b) (D.left a c) ≫ D.right a b

def MonoFamilyAtlas.readTwo (a b c : I) : D.Triple a b c ⟶ D.U c :=
  pullback.snd (D.left a b) (D.left a c) ≫ D.right a c

theorem MonoFamilyAtlas.readZero_snd (a b c : I) :
    pullback.snd (D.left a b) (D.left a c) ≫ D.left a c = D.readZero a b c :=
  (pullback.condition (f := D.left a b) (g := D.left a c)).symm

private theorem triple_readOne_to_ambient (a b c : I) :
    D.readOne a b c ≫ D.leg b = D.readZero a b c ≫ D.leg a := by
  simpa only [MonoFamilyAtlas.readOne, MonoFamilyAtlas.readZero, Category.assoc] using
    congrArg (fun f : D.V a b ⟶ A => pullback.fst (D.left a b) (D.left a c) ≫ f) (D.pair a b).w.symm

private theorem triple_readTwo_to_ambient (a b c : I) :
    D.readTwo a b c ≫ D.leg c = D.readZero a b c ≫ D.leg a := by
  rw [← D.readZero_snd a b c]
  simpa only [MonoFamilyAtlas.readTwo, Category.assoc] using
    congrArg (fun f : D.V a c ⟶ A => pullback.snd (D.left a b) (D.left a c) ≫ f) (D.pair a c).w.symm

private def nextFirst (a b c : I) : D.Triple a b c ⟶ D.V b c :=
  (D.pair b c).lift (D.readOne a b c) (D.readTwo a b c)
    ((triple_readOne_to_ambient D a b c).trans (triple_readTwo_to_ambient D a b c).symm)

private def nextSecond (a b c : I) : D.Triple a b c ⟶ D.V b a :=
  pullback.fst (D.left a b) (D.left a c) ≫ D.swap a b

private theorem nextFirst_left (a b c : I) : nextFirst D a b c ≫ D.left b c = D.readOne a b c :=
  (D.pair b c).lift_fst _ _ _

private theorem nextFirst_right (a b c : I) : nextFirst D a b c ≫ D.right b c = D.readTwo a b c :=
  (D.pair b c).lift_snd _ _ _

private theorem nextSecond_left (a b c : I) : nextSecond D a b c ≫ D.left b a = D.readOne a b c := by
  rw [nextSecond, Category.assoc, D.swap_left, MonoFamilyAtlas.readOne]

private theorem nextSecond_right (a b c : I) : nextSecond D a b c ≫ D.right b a = D.readZero a b c := by
  rw [nextSecond, Category.assoc, D.swap_right, MonoFamilyAtlas.readZero]

private theorem next_compatible (a b c : I) : nextFirst D a b c ≫ D.left b c = nextSecond D a b c ≫ D.left b a :=
  (nextFirst_left D a b c).trans (nextSecond_left D a b c).symm

def MonoFamilyAtlas.shiftTriple (a b c : I) : D.Triple a b c ⟶ D.Triple b c a :=
  pullback.lift (nextFirst D a b c) (nextSecond D a b c) (next_compatible D a b c)

theorem MonoFamilyAtlas.shiftTriple_snd (a b c : I) :
    D.shiftTriple a b c ≫ pullback.snd (D.left b c) (D.left b a) =
      pullback.fst (D.left a b) (D.left a c) ≫ D.swap a b :=
  pullback.lift_snd _ _ _

private theorem shiftTriple_fst (a b c : I) :
    D.shiftTriple a b c ≫ pullback.fst (D.left b c) (D.left b a) = nextFirst D a b c :=
  pullback.lift_fst _ _ _

theorem MonoFamilyAtlas.shiftTriple_zero (a b c : I) : D.shiftTriple a b c ≫ D.readZero b c a = D.readOne a b c := by
  rw [MonoFamilyAtlas.readZero, ← Category.assoc, shiftTriple_fst, nextFirst_left]

theorem MonoFamilyAtlas.shiftTriple_one (a b c : I) : D.shiftTriple a b c ≫ D.readOne b c a = D.readTwo a b c := by
  rw [MonoFamilyAtlas.readOne, ← Category.assoc, shiftTriple_fst, nextFirst_right]

theorem MonoFamilyAtlas.shiftTriple_two (a b c : I) : D.shiftTriple a b c ≫ D.readTwo b c a = D.readZero a b c := by
  rw [MonoFamilyAtlas.readTwo, ← Category.assoc]
  exact (congrArg (fun z => z ≫ D.right b a) (D.shiftTriple_snd a b c)).trans (nextSecond_right D a b c)

#print axioms MonoFamilyAtlas.readZero_snd
#print axioms MonoFamilyAtlas.shiftTriple_snd
#print axioms MonoFamilyAtlas.shiftTriple_zero
#print axioms MonoFamilyAtlas.shiftTriple_one
#print axioms MonoFamilyAtlas.shiftTriple_two
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMonoFamilyAtlas
