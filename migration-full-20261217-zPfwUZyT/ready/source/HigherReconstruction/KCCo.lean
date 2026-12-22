import HigherReconstruction.KBDGA

/-! Cohomology is evaluated on representatives in the given enhancement, not an abstract graded model. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG.Interval
open HHPrimitive.COS HHBarMap.DGSide BarCoderivation Enriched
universe u v
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4300
variable {k : Type u} [Field k] {O : Type v} {C : Cat.{u} O} [Enriched k C]
variable (B : DG k C) {X Y Z : O} {i j l : ℤ}

def read (x : B.chain.Cy X Y i) : C.Hom X Y :=
  (B.cohom X Y i (B.chain.cls X Y i x)).val

theorem weight (x : B.chain.Cy X Y i) : read B x ∈ C.W X Y i :=
  (B.cohom X Y i (B.chain.cls X Y i x)).property

theorem read_surj {a : C.Hom X Y} (h : a ∈ C.W X Y i) :
    ∃ x : B.chain.Cy X Y i, read B x = a := by
  obtain ⟨x,hx⟩ := (B.cohom X Y i).surjective ⟨a,h⟩
  obtain ⟨z,rfl⟩ := (At.boundaries (B.chain.raw.space k X Y) (B.chain.d X Y) i).mkQ_surjective x
  exact ⟨z,congrArg Subtype.val hx⟩

theorem read_zero (x : B.chain.Cy X Y i) :
    read B x = 0 ↔ ∃ z ∈ B.chain.raw.W X Y (i-1), B.chain.d X Y z = x.val := by
  rw [← show (B.chain.cls X Y i x = 0) ↔ ∃ z ∈ B.chain.raw.W X Y (i-1), B.chain.d X Y z = x.val from At.zero_iff x]
  constructor
  · intro h
    apply (B.cohom X Y i).injective
    rw [map_zero]
    exact Subtype.ext h
  · intro h
    rw [read,h,map_zero];rfl

theorem read_eq (x y : B.chain.Cy X Y i) :
    read B x = read B y ↔ ∃ z ∈ B.chain.raw.W X Y (i-1), B.chain.d X Y z = x.val - y.val := by
  have e : read B (x-y) = read B x - read B y := by
    simp only [read,map_sub];rfl
  rw [←sub_eq_zero,←e]
  exact read_zero B (x-y)

theorem read_mul (x : B.chain.Cy X Y i) (y : B.chain.Cy Y Z j) (z : B.chain.Cy X Z l)
    (e : i+j=l) (h : z.val = B.chain.raw.mul x.val y.val) :
    read B z = C.mul (read B x) (read B y) := by
  subst l
  rw [show z = B.chain.mul x y from Subtype.ext h]
  exact B.mul x y

theorem contractible (X : O) (h : C.IsZero X) :
    ∃ a ∈ B.chain.raw.W X X (-1), B.chain.d X X a = B.chain.raw.one X := by
  have e : read B (B.chain.one X) = 0 := (B.one X).trans h
  exact (read_zero B _).mp e

#print axioms read_eq
#print axioms read_mul
#print axioms contractible

end HigherReconstruction.Periodic.Cat.DG.Interval
