import D5ActualKMSpinPlusMixedOriginCartanSquare
import D5ActualCentralCutRingPushout

/-! On the actual original mixed ambient, the all-roots-zero quotient
is itself the base change of the literal wall along its actual Cartan
origin. No equation of the line and no regularity are used. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open CategoryTheory CategoryTheory.Limits
universe u
variable (K : Type u) [Field K]

abbrev ActualKMSpinMixedOriginCocone :=
  PushoutCocone (CommRingCat.ofHom (actualKMSpinPlusWallCartanOrigin K))
    (CommRingCat.ofHom (actualKMSpinPlusMixedWallFromBase K))

def actualKMSpinMixedOriginDesc (s : ActualKMSpinMixedOriginCocone K) :
    ActualKMSpinPlusMixedOriginAmbient K →+* s.pt := by
  let f := s.inr.hom.comp (actualKMSpinPlusMixedWallRead K)
  have h : actualKMSpinPlusMixedOriginIdeal K ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    intro a ha
    obtain ⟨j,rfl⟩ := ha
    let x := actualKMSpinPlusWallRead K (MvPolynomial.X j)
    have w := congrArg (fun b : CommRingCat.of (ActualKMSpinPlusWallBase K) ⟶ s.pt => b.hom x)
      s.condition
    change s.inl.hom (actualKMSpinPlusWallCartanOrigin K x) =
      s.inr.hom (actualKMSpinPlusMixedWallFromBase K x) at w
    have h0 : actualKMSpinPlusWallCartanOrigin K x = 0 :=
      actualKMSpinPlusWallCartanOrigin_root K j
    have h1 : actualKMSpinPlusMixedWallFromBase K x =
        actualKMSpinPlusMixedWallRead K (actualKMSpinPlusAmbientRoot K j) :=
      (actualKMSpinPlusMixedWallFromBase_read K _).trans
        (congrArg (actualKMSpinPlusMixedWallRead K) (actualKMSpinPlusMixedAmbientCartan_X K j))
    rw [h0,map_zero,h1] at w
    exact RingHom.mem_ker.mpr w.symm
  exact Ideal.Quotient.lift _ f (fun a ha => RingHom.mem_ker.mp (h ha))

theorem actualKMSpinMixedOriginDesc_read (s : ActualKMSpinMixedOriginCocone K)
    (a : OldVDenseU K) :
    actualKMSpinMixedOriginDesc K s (actualKMSpinPlusMixedOriginRead K a) =
      s.inr.hom (actualKMSpinPlusMixedWallRead K a) := rfl

#print axioms actualKMSpinMixedOriginDesc_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
