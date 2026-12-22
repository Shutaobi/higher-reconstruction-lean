import HigherReconstruction.FBReduced

/-!
# Dualize and assemble the two exact slices over the hypersurface ring
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open scoped Classical
universe u

variable {S R M : Type u} [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
  {m n : ℕ}


variable {h : Hyp S R} {e : Slice S (Fin m → S) (Fin n → S) M} {d : Pair h m n}

namespace Reduced
variable (r : Reduced e d)
section
omit [IsScalarTower S R M]

theorem range_onto : Function.Surjective r.a.rangeRestrict := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

def left : Slice R (LinearMap.range r.a) (Fin n → R) M where
  i := (LinearMap.range r.a).subtype
  p := r.p
  inj := Subtype.val_injective
  onto := r.onto
  exactness := by
    intro y
    rw [r.p_exact]
    exact ⟨fun z => ⟨⟨y,z⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.property⟩

def right : Slice R M (Fin m → R) (LinearMap.range r.a) where
  i := r.j
  p := r.a.rangeRestrict
  inj := r.inj
  onto := r.range_onto
  exactness := by
    intro x
    rw [←r.a_exact]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem dual_left : r.left.Extends R := by
  intro v
  let u := ((v.comp r.a.rangeRestrict).restrictScalars S).comp (h.reduced m)
  have hu (y) : u (d.B y) = 0 := by
    change v (r.a.rangeRestrict (h.reduced m _)) = _
    rw [←r.jp]
    have hz : r.a.rangeRestrict (r.j (e.p y)) = 0 :=
      Subtype.ext ((r.a_exact _).mpr ⟨_,rfl⟩)
    rw [hz,map_zero]
  obtain ⟨g,hg⟩ := d.dual_lift u hu
  refine ⟨g,fun x => ?_⟩
  obtain ⟨z,rfl⟩ := r.range_onto x
  obtain ⟨z,rfl⟩ := h.surj m z
  change g (r.a (h.reduced m z)) = _
  rw [r.aa,hg]
  rfl

end

theorem dual_right : r.right.Extends R := by
  intro v
  let u := (v.restrictScalars S).comp e.p
  have hu (x) : u (d.A x) = 0 := by
    change v (e.p (d.A x)) = _
    rw [r.first,e.zero,map_zero]
  obtain ⟨g,hg⟩ := d.flip.dual_lift u hu
  refine ⟨g,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := e.onto x
  change g (r.j (e.p y)) = _
  rw [r.jp]
  exact hg y

def total : Total R M where
  N := LinearMap.range r.a
  nf := Module.Finite.of_surjective r.a.rangeRestrict r.range_onto
  F := Fin n → R
  G := Fin m → R
  left := r.left
  right := r.right
  dual_left := r.dual_left
  dual_right := r.dual_right

#print axioms dual_left
#print axioms dual_right
#print axioms total
end Reduced
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

