import HigherReconstruction.DiagonalBRTVNativeTopFreeStalkMap31
import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31

/-! Exact rows of the cone on the prescribed top-degree free cover.
Only the signed two slots of the original chain cone are used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u
variable {R : Type u} [CommRing R]
variable (B : BoundedCoh R) (a : ℤ) {m : ℕ}
variable (p : (Fin m → R) →ₗ[R] B.cochain.X (a+1))
variable (hgt : ∀ i : ℤ, a+1 < i → Subsingleton (B.cochain.X i))

abbrev actualNativeTopFreeCoverCone31 : BoundedCoh R :=
  chainCone31 (actualNativeTopFreeStalkMap31 B (a+1) p hgt)

theorem actualNativeTopFreeCoverCone_incoming_onto31 (hp : Function.Surjective p) :
    Function.Surjective ((actualNativeTopFreeCoverCone31 B a p hgt).cochain.d a) := by
  let P := actualNativeTopFreeStalk31 R m (a+1)
  intro y
  change B.cochain.X (a+1) × P.cochain.X ((a+1)+1) at y
  letI : Subsingleton (P.cochain.X ((a+1)+1)) :=
    actualNativeTopFreeStalk_outside31 m (by omega : a+1+1 ≠ a+1)
  obtain ⟨b,hb⟩ := hp y.1
  obtain ⟨x,hx⟩ := actualNativeTopFreeStalkRead_onto31 (R:=R) m (a+1) b
  refine ⟨((0 : B.cochain.X a), x), ?_⟩
  apply Prod.ext
  · change B.cochain.d a 0 +
      (show Chain P.cochain B.cochain from actualNativeTopFreeStalkMap31 B (a+1) p hgt).app
        (a+1) x = y.1
    rw [map_zero, zero_add, actualNativeTopFreeStalkMap_top31 B (a+1) p hgt x, hx, hb]
  · exact Subsingleton.elim _ _

theorem actualNativeTopFreeCoverCone_above31 (i : ℤ) (hi : a+1 < i) :
    Subsingleton ((actualNativeTopFreeCoverCone31 B a p hgt).cochain.X i) := by
  letI : Subsingleton (B.cochain.X i) := hgt i hi
  letI : Subsingleton ((actualNativeTopFreeStalk31 R m (a+1)).cochain.X (i+1)) :=
    actualNativeTopFreeStalk_outside31 m (by omega : i+1 ≠ a+1)
  change Subsingleton (B.cochain.X i × (actualNativeTopFreeStalk31 R m (a+1)).cochain.X (i+1))
  infer_instance

theorem actualNativeTopFreeCoverCone_below31 {l : ℤ} (hla : l ≤ a)
    (hlo : ∀ j : ℤ, j < l → Subsingleton (B.cochain.X j)) (i : ℤ) (hi : i < l) :
    Subsingleton ((actualNativeTopFreeCoverCone31 B a p hgt).cochain.X i) := by
  letI : Subsingleton (B.cochain.X i) := hlo i hi
  letI : Subsingleton ((actualNativeTopFreeStalk31 R m (a+1)).cochain.X (i+1)) :=
    actualNativeTopFreeStalk_outside31 m (by omega : i+1 ≠ a+1)
  change Subsingleton (B.cochain.X i × (actualNativeTopFreeStalk31 R m (a+1)).cochain.X (i+1))
  infer_instance

#print axioms actualNativeTopFreeCoverCone_incoming_onto31
#print axioms actualNativeTopFreeCoverCone_above31
#print axioms actualNativeTopFreeCoverCone_below31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
