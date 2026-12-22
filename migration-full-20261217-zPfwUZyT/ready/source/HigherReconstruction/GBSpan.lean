import HigherReconstruction.GBLeft
import HigherReconstruction.FWGenerate

/-!
# The eleven words span the entire deleted quotient, by the original universal property
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted
open Edge
universe u
variable {K B : Type u} [Field K] [Ring B] [Algebra K B]
set_option maxHeartbeats 1800000



variable {D : Undeformed K B} (p : Presented D)

theorem surjective : Function.Surjective (encode (K:=K) (remaining p)) := by
  let L := remaining p
  let U := LinearMap.range (encode (K:=K) L)
  let W := U.comap (q D).toLinearMap
  have he (i : V) (y : B) (hy : y ∈ W) : D.E i * y ∈ W := by
    change q D y ∈ U at hy
    obtain ⟨x,hx⟩ := hy
    change q D (D.E i * y) ∈ U
    rw [map_mul,←hx]
    exact ⟨mask i x,(vertex_left L i x).symm⟩
  have ha (a : Edge) (y : B) (hy : y ∈ W) : D.X a * y ∈ W := by
    change q D y ∈ U at hy
    obtain ⟨x,hx⟩ := hy
    change q D (D.X a * y) ∈ U
    rw [map_mul,←hx]
    change (strip D).X a * encode L x ∈ U
    cases a with
    | u₁ => rw [no_u₁ (missing D),zero_mul];exact U.zero_mem
    | u₂ => rw [no_u₂ (missing D),zero_mul];exact U.zero_mem
    | v₁ => rw [no_v₁ (missing D),zero_mul];exact U.zero_mem
    | v₂ => rw [no_v₂ (missing D),zero_mul];exact U.zero_mem
    | plus => exact ⟨actU x,(arrow_U L x).symm⟩
    | minus => exact ⟨actP x,(arrow_P L x).symm⟩
    | qplus => exact ⟨actV' x,(arrow_V L x).symm⟩
    | qminus => exact ⟨actQ' x,(arrow_Q L x).symm⟩
  have hw := Length.exhaustive D p W (show q D 1 ∈ U from
    ⟨seed K,(unit L).trans (map_one (q D)).symm⟩) he ha
  intro z
  obtain ⟨y,rfl⟩ := right_onto K (D.E 1) z
  exact (show y ∈ W from by rw [hw];trivial)

#print axioms surjective
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted

