import HigherReconstruction.DiagonalBRTVCWOmegaCupActualCycles31

/-! Descend the actual full SY cup to its original H⁰ separately
in both factors. This leaf proves independence of representatives,
not associativity and not comparison with a different marked model. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedSingularHom (cochain differential)
open DiagonalClasses (cycles H exacts cls cls_eq)
open DiagonalEnriched (boundaries boundary_at)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem boundedCupCycles_left_boundary31 (a a' : cycles (cochain k A B) 0)
    (b : cycles (cochain k B C) 0) (h : a.val-a'.val ∈ boundaries (cochain k A B) 0) :
    (boundedCupCycles31 k a b).val-(boundedCupCycles31 k a' b).val ∈ boundaries (cochain k A C) 0 := by
  obtain ⟨z,hz⟩ := (boundary_at (D:=cochain k A B) (n:=(-1 : ℤ)) (a.val-a'.val)).mp h
  apply (boundary_at (D:=cochain k A C) (n:=(-1 : ℤ)) _).mpr
  refine ⟨boundedCupFull31 k (-1) 0 z b.val, ?_⟩
  change differential k A C (-1) (boundedCupFull31 k (-1) 0 z b.val) =
    boundedCupFull31 k 0 0 a.val b.val - boundedCupFull31 k 0 0 a'.val b.val
  have hh : differential k A B (-1) z = a.val-a'.val := hz
  rw [boundedCup_left_boundary_read31 k z b,hh,map_sub,LinearMap.sub_apply]

theorem boundedCupCycles_right_boundary31 (a : cycles (cochain k A B) 0)
    (b b' : cycles (cochain k B C) 0) (h : b.val-b'.val ∈ boundaries (cochain k B C) 0) :
    (boundedCupCycles31 k a b).val-(boundedCupCycles31 k a b').val ∈ boundaries (cochain k A C) 0 := by
  obtain ⟨z,hz⟩ := (boundary_at (D:=cochain k B C) (n:=(-1 : ℤ)) (b.val-b'.val)).mp h
  apply (boundary_at (D:=cochain k A C) (n:=(-1 : ℤ)) _).mpr
  refine ⟨boundedCupFull31 k 0 (-1) a.val z, ?_⟩
  change differential k A C (-1) (boundedCupFull31 k 0 (-1) a.val z) =
    boundedCupFull31 k 0 0 a.val b.val - boundedCupFull31 k 0 0 a.val b'.val
  have hh : differential k B C (-1) z = b.val-b'.val := hz
  rw [boundedCup_right_boundary_read31 k a z,hh,map_sub]

private def cupCyclePick31 (A B : BoundedCoh R) (a : H (cochain k A B) 0) :
    cycles (cochain k A B) 0 :=
  Classical.choose ((exacts (cochain k A B) 0).mkQ_surjective a)

private theorem cupCyclePick_cls31 (A B : BoundedCoh R) (a : H (cochain k A B) 0) :
    cls (cochain k A B) 0 (cupCyclePick31 k A B a) = a :=
  Classical.choose_spec ((exacts (cochain k A B) 0).mkQ_surjective a)

def boundedCupHZero31 (a : H (cochain k A B) 0) (b : H (cochain k B C) 0) :
    H (cochain k A C) 0 :=
  cls (cochain k A C) 0 (boundedCupCycles31 k (cupCyclePick31 k A B a) (cupCyclePick31 k B C b))

theorem boundedCupHZero_cls31 (a : cycles (cochain k A B) 0) (b : cycles (cochain k B C) 0) :
    boundedCupHZero31 k (cls (cochain k A B) 0 a) (cls (cochain k B C) 0 b) =
      cls (cochain k A C) 0 (boundedCupCycles31 k a b) := by
  let a' := cupCyclePick31 k A B (cls (cochain k A B) 0 a)
  let b' := cupCyclePick31 k B C (cls (cochain k B C) 0 b)
  have ha : a'.val-a.val ∈ boundaries (cochain k A B) 0 :=
    (cls_eq a' a).mp (cupCyclePick_cls31 k A B (cls (cochain k A B) 0 a))
  have hb : b'.val-b.val ∈ boundaries (cochain k B C) 0 :=
    (cls_eq b' b).mp (cupCyclePick_cls31 k B C (cls (cochain k B C) 0 b))
  calc
    _ = cls (cochain k A C) 0 (boundedCupCycles31 k a b') :=
      (cls_eq _ _).mpr (boundedCupCycles_left_boundary31 k a' a b' ha)
    _ = _ := (cls_eq _ _).mpr (boundedCupCycles_right_boundary31 k a b' b hb)

#print axioms boundedCupCycles_left_boundary31
#print axioms boundedCupCycles_right_boundary31
#print axioms boundedCupHZero31
#print axioms boundedCupHZero_cls31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
