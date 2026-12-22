import HigherReconstruction.D5GeoParityNatural
import HigherReconstruction.D5GeoFoldActions

/-!
Realization data consist of comparison of cohomology with the folded
algebras, maps on representatives, and the two cochain-level
compatibilities for an even multiplier. Neither exactness on cohomology
nor surjectivity of the even reduction is an assumption.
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

structure Special (X : Fold K R W) (Y : Fold K S W') where
  r : W →ₐ[K] W'
  f : R →ₐ[K] S
  square : ∀ a, r (X.i a) = Y.i (f a)
  odd : ∀ b ∈ X.B, r b ∈ Y.B

namespace Special

def reduce (ρ : Special X Y) : X.B →ₗ[K] Y.B :=
  (ρ.r.toLinearMap.comp X.B.subtype).codRestrict Y.B (fun x => ρ.odd x.val x.property)

theorem reduce_apply (ρ : Special X Y) (b : X.B) : (ρ.reduce b).val = ρ.r b.val := rfl

structure Realizes (ρ : Special X Y) (t : R) where
  C : Complex K
  C' : Complex K
  s : Reduction C C'
  odd : Classes C X.B
  even : Classes C.flip R
  surfaceOdd : Classes C' Y.B
  surfaceEven : Classes C'.flip S
  toOdd : Induces s.r odd surfaceOdd ρ.reduce
  toEven : Induces s.r.flip even surfaceEven ρ.f.toLinearMap
  timesOdd : Induces s.t odd odd (X.actions.L t)
  timesEven : Induces s.t.flip even even (LinearMap.mul K R t)
  act : ∀ a : R, ∃ (p : Morph C C) (q : Morph C' C'),
    (∀ x, s.r.f (p.f x) = q.f (s.r.f x)) ∧ (∀ y, s.t.g (p.g y) = p.g (s.t.g y)) ∧
    Induces q surfaceOdd surfaceOdd (Y.actions.L (ρ.f a)) ∧
    Induces p.flip even even (LinearMap.mul K R a)

namespace Realizes

variable {ρ : Special X Y} {t : R} (d : Realizes ρ t)

include d

theorem ker_even (a : R) : ρ.f a=0 ↔ ∃ b : R, t*b=a :=
  d.s.flip.exact_reduction d.timesEven d.toEven a

theorem ker_odd (b : X.B) : ρ.r b.val=0 ↔ ∃ y : X.B, X.i t*y.val=b.val := by
  rw [← reduce_apply,← Submodule.coe_zero (p := Y.B),Subtype.val_inj,
    d.s.exact_reduction d.timesOdd d.toOdd]
  exact exists_congr fun _ => Subtype.ext_iff

theorem sequence :
    ∃ (i : (X.B ⧸ LinearMap.range (X.actions.L t)) →ₗ[K] Y.B)
        (p : Y.B →ₗ[K] LinearMap.ker (LinearMap.mul K R t)),
      (∀ a, i ((LinearMap.range (X.actions.L t)).mkQ a)=ρ.reduce a) ∧
      Function.Injective i ∧ (∀ x, p x=0 ↔ ∃ y, i y=x) ∧ Function.Surjective p := by
  obtain ⟨i,p,hi,_,hinj,ex,surj⟩ :=
    Reduction.short_exact d.timesOdd d.toOdd d.timesEven
  exact ⟨i,p,hi,hinj,ex,surj⟩

theorem lift (e : R) (reg : ∀ y, e*y=y → t*y=0 → y=0)
    (b : Y.B) (hb : Y.i (ρ.f e)*b.val=b.val) : ∃ w : X.B, ρ.r w.val=b.val := by
  obtain ⟨p,q,pr,pt,pa,pb⟩ := d.act e
  obtain ⟨w,hw⟩ := d.s.lift d.surfaceOdd d.even d.toOdd d.timesEven p q pr pt pa pb
    reg b (Subtype.ext hb)
  exact ⟨w,congrArg Subtype.val hw⟩

end Realizes
end Special

end Fold

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
