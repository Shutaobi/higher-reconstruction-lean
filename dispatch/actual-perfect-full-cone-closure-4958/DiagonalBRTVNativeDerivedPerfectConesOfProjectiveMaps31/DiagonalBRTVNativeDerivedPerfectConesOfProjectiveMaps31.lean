import HigherReconstruction.DiagonalBRTVNativeDerivedConeVerdier31
import HigherReconstruction.DiagonalBRTVNativePerfectPullback31

/-! Closure of the actual native R-perfect labels under the actual
derived cone. The named external map input is the comparison for
a bounded projective source (Stacks 13.19.8, Tag 064B), not closure
of the target singularity category or a localization of Q₂. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
universe u
variable {R : Type u} [CommRing R]

/-- The ordinary comparison is used only for surjectivity, and
only from the displayed bounded complex of finite projectives. -/
def NativeBoundedProjectiveQAcHomOnto31 (R : Type u) [CommRing R] : Prop :=
  ∀ {P Y : BoundedCoh R}, NativeBoundedProjective31 P →
    ∀ x : (qAc R).obj P ⟶ (qAc R).obj Y,
      ∃ f : P ⟶ Y, (qAc R).map f = x

theorem nativePerfectChainConeOfTermProjective31 {P Q : BoundedCoh R} (f : P ⟶ Q)
    (hP : NativeBoundedProjective31 P) (hQ : NativeBoundedProjective31 Q) :
    NativeBoundedProjective31 (chainCone31 f) := by
  intro i
  letI : Module.Projective R (Q.cochain.X i) := hQ i
  letI : Module.Projective R (P.cochain.X (i+1)) := hP (i+1)
  change Module.Projective R (Q.cochain.X i × P.cochain.X (i+1))
  infer_instance

theorem nativeDerivedCone_perfect_of_endpoints_and_ProjectiveHomOnto31
    (hMap : NativeBoundedProjectiveQAcHomOnto31 R)
    {A B : FirstDerived R} (f : A ⟶ B)
    (hA : FirstDerivedPerfect31 A) (hB : FirstDerivedPerfect31 B) :
    (nativeDerivedPerfectConeDenom31 R) f := by
  obtain ⟨P,hP,⟨i⟩⟩ := hA
  obtain ⟨Q,hQ,⟨j⟩⟩ := hB
  obtain ⟨g,eg⟩ := hMap hP (i.hom ≫ f ≫ j.inv)
  have hs : i.hom ≫ f = (qAc R).map g ≫ j.hom := by
    rw [eg]
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  let e : Arrow.mk ((qAc R).map g) ≅ Arrow.mk f := Arrow.isoMk' _ _ i j hs
  let r := nativeDerivedArrowRep31 f
  obtain ⟨t⟩ := nativeDerivedCone_iso_of_arrowIso31 (e ≪≫ r.display.symm)
  exact (firstDerivedPerfect31_iff_of_iso t).mp
    (nativePerfectK31_of_projective (nativePerfectChainConeOfTermProjective31 g hP hQ))

#print axioms NativeBoundedProjectiveQAcHomOnto31
#print axioms nativePerfectChainConeOfTermProjective31
#print axioms nativeDerivedCone_perfect_of_endpoints_and_ProjectiveHomOnto31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
