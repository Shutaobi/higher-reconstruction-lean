import HigherReconstruction.GTAction
import HigherReconstruction.GTBase

/-!
# Specialized cokernel as a module on the hypersurface ring, with exact quotient
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity
universe u
variable {K S R M : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
set_option maxHeartbeats 1200000

variable {f : S}


variable {T : Type u} [CommRing T] [Algebra K S] [Algebra K T] {g : T}
attribute [local instance] MF.scalars

namespace Disk.Cut
variable {D : Disk K S T} {B : MF S f m n}
    {e : Slice S (Fin m → S) (Fin n → S) M}
    (q : Cut D B e) (eg : D.φ f = g)
    [Module (RingOf f) M] [IsScalarTower S (RingOf f) M]

/-- The reduced semilinear map with scalars on the hypersurfaces,
rather than on the two ambient disks. -/
def over : M →ₛₗ[(D.onRing eg).toRingHom] ((D.reduce B).retag eg).Coker where
  toFun := q.π
  map_add' := map_add q.π
  map_smul' := by
    intro a x
    obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective a
    change q.π (algebraMap S (RingOf f) s • x) = D.φ s • q.π x
    rw [IsScalarTower.algebraMap_smul,map_smulₛₗ]
    rfl

theorem over_onto : Function.Surjective (q.over eg) := q.onto

theorem over_zero (x : M) :
    q.over eg x = 0 ↔ ∃ y : M, project K f D.t • y = x := by
  change q.π x = 0 ↔ ∃ y : M, algebraMap S (RingOf f) D.t • y = x
  simp only [q.ker,IsScalarTower.algebraMap_smul]

#print axioms over
#print axioms over_zero
end Disk.Cut

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

