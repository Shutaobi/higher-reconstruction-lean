import HigherReconstruction.D5GeoMFIntrinsic
import HigherReconstruction.D5GeoMFRealization

/-!
# The specialized algebra map on the actual cohomology of two matrix factorizations
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF
open Models
universe u
variable {K S T : Type u} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
  {m n : ℕ} {f : S} {F : MF S f m n}
  {R P Q : Type u} [Ring R] [Algebra K R] [Ring P] [Algebra K P] [Ring Q] [Algebra K Q]
set_option maxHeartbeats 1400000



namespace Even
variable (D : Disk K S T) (A : F.Even K R) (B : (D.reduce F).Even K P)

def spec : R →ₐ[K] P :=
  AlgHom.ofLinearMap (Models.dE D A.models B.models) (Models.dE_one _ _ _) (Models.dE_mul _ _ _)

theorem spec_apply (x : F.ZE K) :
    spec D A B (A.classes.q x)=B.classes.q ((F.cut D).flip.cycles x) :=
  Models.dE_apply D A.models B.models x

theorem spec_kernel {t : R} (ht : A.classes.q (F.time D) = t) (a : R) :
    spec D A B a = 0 ↔ ∃ b, t*b=a :=
  Models.even_kernel D A.models B.models ht a

theorem spec_transport (θ : P ≃ₐ[K] Q) (a : R) :
    spec D A (B.transport θ) a = θ (spec D A B a) := by
  obtain ⟨x,rfl⟩ := A.classes.onto a
  rw [spec_apply,spec_apply,transport_apply]

#print axioms spec
#print axioms spec_apply
#print axioms spec_kernel
#print axioms spec_transport
end Even

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF

