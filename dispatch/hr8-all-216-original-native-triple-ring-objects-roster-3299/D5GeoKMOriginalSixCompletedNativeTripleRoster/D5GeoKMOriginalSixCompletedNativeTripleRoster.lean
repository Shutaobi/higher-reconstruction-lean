import D5GeoKMOriginalSixCompletedNativePairRoster
import D5GeoKMOriginalNativeVVVOverWire
import D5GeoKMOriginalNativeVVToMixed

/-! The 216 native triple opens of the same original completed atlas.
A mixed triple always uses the original mixed D(U·Pᵥ); the triple
of sixth charts is the entire original sixth. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
open CategoryTheory CategoryTheory.Limits
open HROriginalFirstUWireSide HROriginalFirstVWireSide HROriginalSixCompletedNativeRingRoster
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

def originalSixCompletedNativeTripleRing :
    Option (Fin 5) → Option (Fin 5) → Option (Fin 5) → CommRingCat.{u}
  | none, none, none => originalSixCompletedNativeRing c i none
  | some r, some s, some t => CommRingCat.of (OriginalNativeVVV c i r s t)
  | _, _, _ => CommRingCat.of (ActualCompletedVNativeMixed c i)

def originalSixCompletedNativeTripleLeft : (a b d : Option (Fin 5)) →
    originalSixCompletedNativePairRing c i a b ⟶ originalSixCompletedNativeTripleRing c i a b d
  | none, none, none => 𝟙 _
  | none, none, some _ => CommRingCat.ofHom (originalMixedNativeFromSixth c i)
  | none, some _, none => 𝟙 _
  | none, some _, some _ => 𝟙 _
  | some _, none, none => 𝟙 _
  | some _, none, some _ => 𝟙 _
  | some r, some s, none => originalNativeVVToMixed c i r s
  | some r, some s, some t => originalNativeVVVLeft c i r s t

def originalSixCompletedNativeTripleRight : (a b d : Option (Fin 5)) →
    originalSixCompletedNativePairRing c i a d ⟶ originalSixCompletedNativeTripleRing c i a b d
  | none, none, none => 𝟙 _
  | none, some _, none => CommRingCat.ofHom (originalMixedNativeFromSixth c i)
  | none, none, some _ => 𝟙 _
  | none, some _, some _ => 𝟙 _
  | some _, none, none => 𝟙 _
  | some _, some _, none => 𝟙 _
  | some r, none, some t => originalNativeVVToMixed c i r t
  | some r, some s, some t => originalNativeVVVRight c i r s t

#print axioms originalSixCompletedNativeTripleLeft
#print axioms originalSixCompletedNativeTripleRight
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
