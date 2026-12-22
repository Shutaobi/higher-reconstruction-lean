import HigherReconstruction.FDWeak

/-!
Write the regular sequence in the order p,q,r. In Depth.Weak,
parameters are stored last first. No regularity on a quotient of
the Hom complex is postulated.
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

theorem singleton (x : M) : x ∈ part [p] M ↔ ∃ u : M, p • u = x := by
  rw [cons]
  constructor
  · rintro ⟨z,hz,u,hu⟩
    rw [nil] at hz
    exact ⟨u,by rwa [hz,zero_add] at hu⟩
  · rintro ⟨u,hu⟩
    exact ⟨0,(nil _).mpr rfl,u,by rw [zero_add,hu]⟩

theorem pair (x : M) :
    x ∈ part [q,p] M ↔ ∃ u v : M, p • u + q • v = x := by
  rw [cons]
  constructor
  · rintro ⟨z,hz,v,hv⟩
    obtain ⟨u,rfl⟩ := (singleton z).mp hz
    exact ⟨u,v,hv⟩
  · rintro ⟨u,v,hv⟩
    exact ⟨_,(singleton _).mpr ⟨u,rfl⟩,v,hv⟩

theorem cancel (reg : Weak M [q,p]) : Function.Injective (fun x : M => p • x) := by
  rw [Weak,Weak] at reg
  intro x y e
  apply sub_eq_zero.mp
  apply (nil (S:=R) _).mp
  apply reg.1.2
  rw [nil,smul_sub]
  exact sub_eq_zero.mpr e

theorem second (reg : Weak M [q,p]) (x y : M) (e : q • x=p • y) :
    ∃ u : M, p • u=x := by
  rw [Weak] at reg
  exact (singleton x).mp (reg.2 _ ((singleton _).mpr ⟨y,e.symm⟩))

theorem third (reg : Weak M [r,q,p]) (x y z : M)
    (e : r • x = q • y - p • z) :
    ∃ u v : M, p • u + q • v=x := by
  rw [Weak] at reg
  apply (pair x).mp
  apply reg.2
  exact (pair _).mpr ⟨-z,y,by rw [smul_neg,add_comm,e,sub_eq_add_neg]⟩

end Koszul
end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
