import HigherReconstruction.DiagonalBRTVNativePerfectConeTrace31

/-! Concatenate concrete elementary perfect-cone certificates without
replacing the chain arrows or asserting perfectness of the total cone. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
universe u
variable {R : Type u} [CommRing R]

theorem nativePerfectConeTrace_comp31 {A B : BoundedCoh R} {s : A ⟶ B}
    (hs : NativePerfectConeTrace31 R s) :
    ∀ {C : BoundedCoh R} (t : B ⟶ C), NativePerfectConeTrace31 R t →
      NativePerfectConeTrace31 R (s ≫ t) := by
  induction hs with
  | nil _ =>
      intro C t ht
      simpa only [Category.id_comp] using ht
  | cons p q hp _ ih =>
      intro C t ht
      have htail := ih t ht
      simpa only [Category.assoc] using
        (NativePerfectConeTrace31.cons (R:=R) p (q ≫ t) hp htail)

#print axioms nativePerfectConeTrace_comp31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
