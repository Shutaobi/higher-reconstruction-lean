import HigherReconstruction.D5GeoJetIntrinsic
import HigherReconstruction.D5GeoJetContact
/-! The actual separation criterion with both contact-obstruction
certificates. All fields are proved over an arbitrary characteristic
zero field. In particular the ambient jet automorphism is not required
to preserve the split axis or the weights. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Jets22
open V QuotientLift QuotientTangent QuotientContact
open MvPowerSeries (X C constantCoeff)
open Singular (polys subAt ordinary)
universe u
variable {K : Type u} [Field K]
local notation "m" => ordinary K
local notation "𝕏" => (X x : S K)
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable [CharZero K] {c d : K}

structure Detection (c d : K) : Prop where
  at_origin : (Affine.maximal c).IsMaximal ∧ (Affine.maximal d).IsMaximal
  delta : (δ : S K) ∉ contactIdeal H ⊔ W 23
  next : (H₁ : S K) ∉ contactIdeal Hstar
  completed : Nonempty (Local.BaseRing c ≃ₐ[K] Local.BaseRing d) ↔ c=d
  intrinsic : Nonempty (Germ c ≃ₐ[K] Germ d) ↔ c=d
  ambient : Contact c d ↔ c=d
  formal : FormalContact c d → c=d

theorem detect (c d : K) : Detection c d :=
  ⟨⟨Affine.germ_maximal c,Affine.germ_maximal d⟩,
    obstructions.1,obstructions.2,completed_iff,intrinsic_iff,contact_iff,distinguish_formal⟩

omit [CharZero K] in
theorem Detection.separate (h : Detection c d) (ne : c ≠ d) :
    IsEmpty (Local.BaseRing c ≃ₐ[K] Local.BaseRing d) ∧
    IsEmpty (Germ c ≃ₐ[K] Germ d) ∧ ¬ Contact c d ∧ ¬ FormalContact c d :=
  ⟨⟨fun e => ne (h.completed.mp ⟨e⟩)⟩,⟨fun e => ne (h.intrinsic.mp ⟨e⟩)⟩,
    fun e => ne (h.ambient.mp e),fun e => ne (h.formal e)⟩

end Jets22
end HigherReconstruction.D5Contact.Formal.Geometry
