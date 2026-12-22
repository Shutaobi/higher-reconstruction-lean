import HigherReconstruction.HHPeriodTriangles

/-! # Finite sums in thick closure without an extra additivity axiom
A cone of 0 : X[-1] → Y receives a section from X and a retraction onto Y.
Correct the section by its Y-component, obtaining the required retract of
the cone from just a decomposition of an identity into two composites.
-/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
universe u v
variable {O : Type v} {C : Cat.{u} O} {X Y W J B : O}


theorem comp_sub (f : C.Hom X Y) (g h : C.Hom Y W) :
    C.mul f (g-h) = C.mul f g - C.mul f h := by
  apply eq_sub_iff_add_eq.mpr
  rw [← C.mul_add,sub_add_cancel]

theorem sub_comp (f g : C.Hom X Y) (h : C.Hom Y W) :
    C.mul (f-g) h = C.mul f h - C.mul g h := by
  apply eq_sub_iff_add_eq.mpr
  rw [← C.add_mul,sub_add_cancel]

theorem Triangle.zero_sum {b : C.Hom Y B} {c : C.Hom B J}
    (tr : C.Triangle 0 b c) (s : C.Iso J X (-1)) :
    ∃ (i : C.Hom X B) (p : C.Hom B X) (r : C.Hom B Y),
      i ∈ C.W X B 0 ∧ p ∈ C.W B X 0 ∧ r ∈ C.W B Y 0 ∧
      C.mul i p = C.one X ∧ C.mul b r = C.one Y ∧ C.mul i r = 0 ∧ C.mul b p = 0 := by
  have bc : C.mul b c = 0 := by
    have h := congrArg Subtype.val ((tr.cov₂ Y 0).zero ⟨C.one Y,C.one_mem Y⟩)
    change C.mul (C.mul (C.one Y) b) c = 0 at h
    rwa [C.one_mul] at h
  have inv : s.inv ∈ C.W X J (0+1) := by simpa using s.cog
  obtain ⟨i,hi⟩ := (tr.cov₃ X 0 ⟨s.inv,inv⟩).mp (Subtype.ext (C.mul_zero s.inv))
  obtain ⟨r,hr⟩ := (tr.ctr₃ Y 0 ⟨C.one Y,C.one_mem Y⟩).mp (Subtype.ext (C.zero_mul (C.one Y)))
  have ic : C.mul i.val c = s.inv := congrArg Subtype.val hi
  have br : C.mul b r.val = C.one Y := congrArg Subtype.val hr
  refine ⟨i.val - C.mul (C.mul i.val r.val) b, C.mul c s.hom, r.val,
    (C.W X B 0).sub_mem i.property (C.mul_mem' (C.mul_mem i.property r.property) tr.gb (by decide)),
    C.mul_mem' tr.gc s.grade (by decide),r.property,?_,br,?_,?_⟩
  · rw [sub_comp,← C.assoc,ic,s.right,C.assoc,← C.assoc b,bc,C.zero_mul,C.mul_zero,sub_zero]
  · rw [sub_comp,C.assoc,br,C.mul_one,sub_self]
  · rw [← C.assoc,bc,C.zero_mul]

theorem Thick.two {P : O → Prop} (h : C.Thick P) (sh : C.Shifts) (co : C.Cones)
    (hx : P X) (hy : P Y) {a : C.Hom W X} {a' : C.Hom X W}
    {b : C.Hom W Y} {b' : C.Hom Y W} (ha : a ∈ C.W W X 0) (ha' : a' ∈ C.W X W 0)
    (hb : b ∈ C.W W Y 0) (hb' : b' ∈ C.W Y W 0)
    (sum : C.mul a a' + C.mul b b' = C.one W) : P W := by
  obtain ⟨J,⟨s⟩⟩ := sh X (-1)
  have hj := h.split s.grade s.cog s.left hx
  obtain ⟨B,j,c,tr⟩ := co (0 : C.Hom J Y) (C.W J Y 0).zero_mem
  have hz := h.cone tr hj hy
  obtain ⟨i,p,r,hi,hp,hr,ip,jr,ir,jp⟩ := tr.zero_sum s
  refine h.split (s:=0)
    ((C.W W B 0).add_mem (C.mul_mem' ha hi (by decide)) (C.mul_mem' hb tr.gb (by decide)))
    ((C.W B W (-0)).add_mem (C.mul_mem' hp ha' (by decide)) (C.mul_mem' hr hb' (by decide))) ?_ hz
  rw [C.add_mul,C.mul_add,C.mul_add,C.assoc a,C.assoc a,C.assoc b,C.assoc b,
    ← C.assoc i,← C.assoc i,← C.assoc j,← C.assoc j,ip,jr,ir,jp,
    C.one_mul,C.zero_mul,C.mul_zero,C.zero_mul,C.mul_zero,C.one_mul,zero_add,add_zero,sum]

#print axioms Triangle.zero_sum
#print axioms Thick.two
end HigherReconstruction.Periodic.Cat

