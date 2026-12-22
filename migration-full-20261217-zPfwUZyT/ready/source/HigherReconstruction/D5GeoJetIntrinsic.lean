import HigherReconstruction.D5GeoJetFibre
import HigherReconstruction.D5GeoClosedPoint
/-! The truncated test can be stated intrinsically at the maximal ideal
of the D₅ base, not just in its four-variable presentation. -/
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

abbrev Germ (c : K) := Local.BaseRing c ⧸ (Affine.maximal c)^23

def intrinsic (c : K) : Germ c ≃ₐ[K] Fibre c := by
  refine (Ideal.quotientEquivAlgOfEq K ?_).trans
    (DoubleQuot.quotQuotEquivQuotSupₐ K (Local.equation c) (m^23))
  rw [Ideal.map_pow]
  rfl

variable [CharZero K] {c d : K}

/-- Any K-algebra equivalence of these ordinary Artin algebras suffices;
no marks on generators, equations or ideals are implicit. -/
theorem intrinsic_iff : Nonempty (Germ c ≃ₐ[K] Germ d) ↔ c = d := by
  constructor
  · rintro ⟨e⟩
    exact distinguish_fibres (((intrinsic c).symm.trans e).trans (intrinsic d))
  · rintro rfl; exact ⟨AlgEquiv.refl⟩

theorem completed_iff :
    Nonempty (Local.BaseRing c ≃ₐ[K] Local.BaseRing d) ↔ c = d := by
  constructor
  · rintro ⟨e⟩
    exact distinguish_hypersurface_quotients (c:=c) (c':=d) e
  · rintro rfl; exact ⟨AlgEquiv.refl⟩

end Jets22
end HigherReconstruction.D5Contact.Formal.Geometry
