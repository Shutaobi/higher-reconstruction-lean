import HigherReconstruction.GGPrincipal
import HigherReconstruction.D5GeoPush
import HigherReconstruction.D5GeoSupport

/-!
# The actual open complement of the D₅ singular section controls the push map
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open GenericDoubleRoot Singular
open scoped TensorProduct

universe u
variable {K : Type u} [Field K] {c : K}
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 1200000

open Singular

namespace Zariski
variable [CharZero K]

/-- The Zariski open cut out by the absolute Jacobian, on the actual
complete hypersurface rather than on the ring before completion. -/
def smooth (c : K) (p : Ideal (Local.BaseRing c)) : Prop :=
  ¬ Section.absolute c ≤ p.comap (Ideal.Quotient.mk (Local.equation c))

theorem smooth_iff (c : K) (p : Ideal (Local.BaseRing c)) [p.IsPrime] :
    smooth c p ↔ ¬ RingHom.ker (Local.readSection c) ≤ p := by
  apply not_congr
  constructor
  · intro h a ha
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    change x ∈ p.comap (Ideal.Quotient.mk (Local.equation c))
    have hr : (Section.absolute c).radical ≤
        p.comap (Ideal.Quotient.mk (Local.equation c)) :=
      Ideal.IsPrime.radical_le_iff (by infer_instance) |>.mpr h
    rw [(Section.common_radical c).2] at hr
    exact hr ha
  · intro h x hx
    exact h (show Ideal.Quotient.mk _ x ∈ RingHom.ker (Local.readSection c)
      from Section.absolute_le c hx)

variable {X Y : Type u} [AddCommGroup X] [Module (Local.BaseRing c) X]
    [AddCommGroup Y] [Module (Local.BaseRing c) Y]

def Off (c : K) {X Y : Type u} [AddCommGroup X] [Module (Local.BaseRing c) X]
    [AddCommGroup Y] [Module (Local.BaseRing c) Y]
    (f : X →ₗ[Local.BaseRing c] Y) : Prop :=
  ∀ (p : Ideal (Local.BaseRing c)) [p.IsPrime], smooth c p →
      Function.Bijective (localized p.primeCompl f)

theorem on_principal {f : X →ₗ[Local.BaseRing c] Y} (off : Off c f)
    (a : Local.BaseRing c) (h : Local.readSection c a = 0) :
    Function.Bijective (RegularPair.localized a f) :=
  principal f a (fun p _ ha => off p ((smooth_iff c p).mpr (fun le => ha (le h))))

end Zariski
#print axioms Zariski.smooth_iff
#print axioms Zariski.on_principal
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

