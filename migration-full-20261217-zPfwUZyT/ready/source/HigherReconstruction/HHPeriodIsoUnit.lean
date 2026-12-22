import HigherReconstruction.HHPeriodProduct
import HigherReconstruction.HHPeriodYoneda

/-!
# The period on isomorphic objects

An invertible homogeneous endomorphism of an object is represented by
a period in its dg algebra. Conjugation uses the degree-zero isomorphism
in the singularity category, not a fictitious equality of dg end rings.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
open HHPrimitive.COS HHBarMap.DGSide
variable {k : Type u} [Field k] {O : Type v} {C : Cat.{u} O} [Enriched k C]
  {X Y : O} {i j : ℤ}

namespace DG
variable (B : DG k C)

def iso_of_period (p : PeriodUnit (B.endDG X) i) : C.Iso X X i :=
  let a := (B.endThick X).period p
  ⟨a.hom,a.inv,a.grade,a.cog,a.left,a.right⟩

theorem cycle (x : C.Hom X X) (h : x ∈ C.W X X i) :
    ∃ z : Cy (B.endDG X) i, (B.cohom X X i (cls (B.endDG X) i z)).val = x := by
  obtain ⟨w,e⟩ := (B.cohom X X i).surjective ⟨x,h⟩
  obtain ⟨z,rfl⟩ := (At.boundaries (B.endDG X).W (B.endDG X).d i).mkQ_surjective w
  exact ⟨z,congrArg Subtype.val e⟩

theorem inverse_cycles (x : Cy (B.endDG X) i) (y : Cy (B.endDG X) j)
    (e : i+j=0) (a : C.mul (B.cohom X X j (cls (B.endDG X) j y)).val
      (B.cohom X X i (cls (B.endDG X) i x)).val = C.one X) :
    ∃ z ∈ (B.endDG X).W (-1), (B.endDG X).d z = x.val * y.val - 1 := by
  apply (cls_eq (product x y e) (unitCy (B.endDG X))).mp
  apply (B.cohom X X 0).injective
  apply Subtype.ext
  rw [← B.end_mul X y x e,B.end_one]
  exact a

theorem period_of_iso (p : C.Iso X X i) : Nonempty (PeriodUnit (B.endDG X) i) := by
  obtain ⟨x,hx⟩ := B.cycle _ p.grade
  obtain ⟨y,hy⟩ := B.cycle _ p.cog
  refine ⟨⟨x,y,B.inverse_cycles x y (by omega) ?_,B.inverse_cycles y x (by omega) ?_⟩⟩
  · rw [hx,hy,p.right]
  · rw [hx,hy,p.left]

theorem transfer_period (e : C.Iso X Y 0) (p : PeriodUnit (B.endDG Y) i) :
    Nonempty (PeriodUnit (B.endDG X) i) :=
  B.period_of_iso ((e.comp (B.iso_of_period p) (zero_add i)).comp e.symm (by omega))

end DG
end Cat

end HigherReconstruction.Periodic
