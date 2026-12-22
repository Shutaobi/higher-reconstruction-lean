import HigherReconstruction.D5GeoParityRealization
import HigherReconstruction.D5GeoSandwichImage

/-!
Lift e h e by exactness, then compress in the source corner.
Handle a possibly unmarked geometric comparison by relabeling
the even inclusion on the special fibre, not the reduction on the
ambient algebra of maps.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
universe u
variable {K R S W W' : Type u} [Field K]
    [Ring R] [Algebra K R] [Ring S] [Algebra K S]
    [Ring W] [Algebra K W] [Ring W'] [Algebra K W']
    {X : Fold K R W} {Y : Fold K S W'} {φ : R ≃ₐ[K] S}

open Parity
namespace Fold

namespace Special

def rebase (ρ : Special X Y) (α : S ≃ₐ[K] S) : Special X (Y.relabel α) where
  r := ρ.r
  f := α.symm.toAlgHom.comp ρ.f
  square a := by
    change ρ.r (X.i a)=Y.i (α (α.symm (ρ.f a)))
    rw [ρ.square,α.apply_symm_apply]
  odd := ρ.odd

variable {ρ : Special X Y} {t : R}

namespace Realizes

def rebase (d : Realizes ρ t) (α : S ≃ₐ[K] S) : Realizes (ρ.rebase α) t where
  C := d.C
  C' := d.C'
  s := d.s
  odd := d.odd
  even := d.even
  surfaceOdd := d.surfaceOdd
  surfaceEven :=
    { q := α.symm.toLinearMap.comp d.surfaceEven.q
      onto := α.symm.surjective.comp d.surfaceEven.onto
      zero := fun z => by
        change α.symm (d.surfaceEven.q z)=0 ↔ _
        rw [map_eq_zero_iff _ α.symm.injective,d.surfaceEven.zero] }
  toOdd := d.toOdd
  toEven := fun z => congrArg α.symm (d.toEven z)
  timesOdd := d.timesOdd
  timesEven := d.timesEven
  act a := by
    obtain ⟨p,q,h,g,ho,he⟩ := d.act a
    refine ⟨p,q,h,g,?_,he⟩
    intro z
    apply Subtype.ext
    change (d.surfaceOdd.q (q.cycles z)).val =
      Y.i (α (α.symm (ρ.f a)))*(d.surfaceOdd.q z).val
    rw [ho,α.apply_symm_apply]
    rfl

variable (d : Realizes ρ t)
include d

theorem corner (e : R) (idem : e*e=e) (reg : ∀ y, e*y=y → t*y=0 → y=0)
    {b : W'} (odd : b ∈ Y.B) (sup : Supported (Y.i (ρ.f e)) b) :
    ∃ w : W, w ∈ X.B ∧ Supported (X.i e) w ∧ ρ.r w=b := by
  obtain ⟨x,hx⟩ := d.lift e reg ⟨b,odd⟩ sup.1
  have ie : X.i e * X.i e = X.i e := by rw [← map_mul,idem]
  refine ⟨X.i e*x.val*X.i e,X.right (X.left _ x.property) _,⟨?_,?_⟩,?_⟩
  · rw [← mul_assoc,← mul_assoc,ie]
  · rw [mul_assoc (X.i e*x.val),ie]
  · change ρ.r x.val=b at hx
    rw [map_mul,map_mul,ρ.square,hx,sup.1,sup.2]

theorem lift_shift (e : R) (idem : e*e=e) (reg : ∀ y, e*y=y → t*y=0 → y=0)
    (h : W'ˣ) (odd : h.val ∈ Y.B) (comm : Y.i (ρ.f e)*h.val = h.val*Y.i (ρ.f e)) :
    ∃ w : W, w ∈ X.B ∧ Supported (X.i e) w ∧ ρ.r w=Y.i (ρ.f e)*h.val := by
  let g := Y.specialUnit (ρ.f e) (by rw [← map_mul,idem]) h odd comm
  exact d.corner e idem reg g.odd g.corner

end Realizes
end Special

end Fold

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
