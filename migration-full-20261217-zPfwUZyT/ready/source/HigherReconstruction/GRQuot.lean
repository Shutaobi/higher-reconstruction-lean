import HigherReconstruction.GRExact

/-!
# Literal comparison of M/tM with the cokernel of the surface factorization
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


/-- Multiplication by the distinguished parameter on the actual module. -/
def time (M : Type u) [AddCommGroup M] [Module S M] : Submodule S M :=
  LinearMap.range (LinearMap.lsmul S M D.t)

theorem time_mem (x : M) : x ∈ D.time M ↔ ∃ z : M, D.t • z = x := Iff.rfl

variable {D F e}
namespace Cut
variable (q : Cut D F e)

/-- For this comparison the target is viewed as an S-module via the
actual quotient morphism, even when an unrelated algebra S→T also exists. -/
def quotient :
    letI := Module.compHom (D.reduce F).Coker D.φ.toRingHom
    (M ⧸ D.time M) ≃ₗ[S] (D.reduce F).Coker := by
  letI := Module.compHom (D.reduce F).Coker D.φ.toRingHom
  let p : M →ₗ[S] (D.reduce F).Coker :=
    { toFun := q.π
      map_add' := q.π.map_add
      map_smul' := fun a x => q.π.map_smulₛₗ a x }
  have hk : D.time M = LinearMap.ker p :=
    Submodule.ext fun x => (D.time_mem x).trans (q.ker x).symm
  exact (Submodule.quotEquivOfEq _ _ hk).trans (p.quotKerEquivOfSurjective q.onto)

theorem quotient_mk (x : M) :
    q.quotient (Submodule.Quotient.mk x) = q.π x := rfl

theorem quotient_lift (v : Fin n → S) :
    q.quotient (Submodule.Quotient.mk (e.p v)) = (D.reduce F).proj (D.onFree n v) :=
  q.square v

#print axioms quotient
#print axioms quotient_lift
end Cut

end Disk
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

