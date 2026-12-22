import HigherReconstruction.D5GeoKoszulObstruction
import HigherReconstruction.D5GeoKoszulHom
import HigherReconstruction.D5GeoStableHom

/-!
The first three terms of Hom applied to an arbitrary presentation.
No Ext vanishing is assumed in deriving exactness at the middle term.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
namespace Koszul
open FiniteQuotient.Recognition.Periodic
open Depth
universe u
variable {R M P N : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N]
    {p q r : R}
set_option maxHeartbeats 300000

open Fibre.Through
variable (s : Slice R N P M)

theorem restrict_injective : Function.Injective (restrict M s.p) := by
  intro a b e
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := s.onto x
  exact LinearMap.congr_fun e v

theorem restrict_kernel (g : P →ₗ[R] M) :
    restrict M s.i g=0 ↔ ∃ y, restrict M s.p y=g := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := s.descend g (fun v => LinearMap.congr_fun h v)
    exact ⟨y,LinearMap.ext hy⟩
  · rintro ⟨y,rfl⟩
    apply LinearMap.ext
    intro v
    change y (s.p (s.i v))=0
    rw [s.zero,map_zero]

theorem extend (m : Weak M [q,p]) (e : Weak (Module.End R M) [r,q,p])
    (x : N →ₗ[R] M) (u v w : P →ₗ[R] M)
    (hu : u.comp s.i=p • x) (hv : v.comp s.i=q • x) (hw : w.comp s.i=r • x) :
    ∃ y : P →ₗ[R] M, y.comp s.i=x := by
  obtain ⟨u',v',h,_,eq⟩ := correct (restrict M s.p) (restrict M s.i)
    (restrict_injective s) (restrict_kernel s) e (x:=x) (u:=u) (v:=v) (w:=w) hu hv hw
  obtain ⟨y,hy⟩ := hom_second m u' v' eq
  refine ⟨y,hom_cancel m ?_⟩
  change p • restrict M s.i y=p • x
  rw [← map_smul,hy,h]


end Koszul
end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
