import HigherReconstruction.GRCoker

/-!
# Specialization descends along the actual free resolution of M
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


/-- This comparison is over φ, not just an additive map between two
abstract cokernels; its values on arbitrary ambient lifts are prescribed. -/
theorem descend (first : F.d₁ = e.i) :
    ∃ q : M →ₛₗ[D.φ.toRingHom] (D.reduce F).Coker,
      ∀ y, q (e.p y) = (D.reduce F).proj (D.onFree n y) := by
  letI := Module.compHom (D.reduce F).Coker D.φ.toRingHom
  let u : (Fin n → S) →ₗ[S] (D.reduce F).Coker :=
    { toFun := fun y => (D.reduce F).proj (D.onFree n y)
      map_add' := fun y z => by rw [map_add,map_add]
      map_smul' := fun a y => by rw [D.onFree_smul,map_smul]; rfl }
  have h (v : Fin m → S) : u (e.i v) = 0 := by
    change (D.reduce F).proj (D.onFree n (e.i v)) = _
    rw [←first,←D.reduce_d₁_apply,MF.proj_zero]
  obtain ⟨q,hq⟩ := e.descend u h
  refine ⟨{ toFun := q
            map_add' := q.map_add
            map_smul' := fun a x => q.map_smul a x },hq⟩

#print axioms descend

end Disk
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

