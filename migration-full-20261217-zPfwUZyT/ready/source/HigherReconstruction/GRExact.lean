import HigherReconstruction.GRDescend
import HigherReconstruction.GRFlat

/-!
# Reduction of coker is the actual module quotient by t
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
universe u
variable {K S T : Type u} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
    {m n p : ℕ} {f : S}
set_option maxHeartbeats 1000000



open FiniteQuotient.Recognition.Periodic

namespace Disk
variable (D : Disk K S T) (F : MF S f m n)
    {M : Type u} [AddCommGroup M] [Module S M]
    (e : Slice S (Fin m → S) (Fin n → S) M)


/-- The two endpoints and both directions of exactness are fixed. -/
structure Cut where
  π : M →ₛₗ[D.φ.toRingHom] (D.reduce F).Coker
  square : ∀ y, π (e.p y) = (D.reduce F).proj (D.onFree n y)
  onto : Function.Surjective π
  ker : ∀ x, π x = 0 ↔ ∃ z : M, D.t • z = x

theorem cut (first : F.d₁ = e.i) : Nonempty (Cut D F e) := by
  obtain ⟨q,hq⟩ := D.descend F e first
  refine ⟨⟨q,hq,?_,?_⟩⟩
  · intro x
    obtain ⟨z,rfl⟩ := (D.reduce F).proj_onto x
    obtain ⟨y,rfl⟩ := D.onFree_onto n z
    exact ⟨e.p y,hq _⟩
  · intro x
    constructor
    · obtain ⟨y,rfl⟩ := e.onto x
      rw [hq,MF.proj_eq]
      rintro ⟨v,hv⟩
      obtain ⟨w,rfl⟩ := D.onFree_onto m v
      rw [D.reduce_d₁_apply,first] at hv
      have h : D.onFree n (y-e.i w) = 0 := by rw [map_sub,hv,sub_self]
      obtain ⟨u,hu⟩ := (D.onFree_ker n _).mp h
      exact ⟨e.p u,by rw [←map_smul,hu,map_sub,e.zero,sub_zero]⟩
    · rintro ⟨z,rfl⟩
      rw [map_smulₛₗ]
      change D.φ D.t • q z = _
      rw [D.kill,zero_smul]

theorem Cut.unique (q r : Cut D F e) : q.π = r.π := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := e.onto x
  rw [q.square,r.square]

#print axioms cut
#print axioms Cut.unique

end Disk
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

