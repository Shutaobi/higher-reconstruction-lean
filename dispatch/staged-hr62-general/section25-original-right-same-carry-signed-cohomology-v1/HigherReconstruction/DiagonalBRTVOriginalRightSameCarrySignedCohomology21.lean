import HigherReconstruction.DiagonalBRTVGivenPerfTwistedLiteralHullImage21
import HigherReconstruction.DiagonalEnhancementRestrict

/-! The same selected two-colour right carry supplies one compatible
family of k-linear maps on every signed cohomology group. These are
obtained from the actual restricted path of q_R, with its original
composition, not from a new graded-algebra equivalence assumption. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
universe u v w
variable {k : Type u} [Field k] {S : Type w}

def SignedCohomologyComparison21 (L M : Table.{u,v,w} k S) : Prop :=
  ∃ E : ∀ a b (n : ℤ), L.Hom a b n ≃ₗ[k] M.Hom a b n,
    (∀ a, E a a 0 (L.ident a) = M.ident a) ∧
    ∀ (a b c : S) (p q n : ℤ) (e : p+q=n)
        (x : L.Hom b c p) (y : L.Hom a b q),
      E a c n (L.comp e x y) = M.comp e (E b c p x) (E a b q y)

theorem Path.signedCohomologyComparison21 {L M : Table.{u,v,w} k S} (p : L.Path M) :
    SignedCohomologyComparison21 L M := by
  induction p with
  | @right L M F =>
      refine ⟨fun a b n => DiagonalClasses.iso (F.f a b) (F.quasi a b) n, ?_, ?_⟩
      · intro a
        exact F.identity a
      · intro a b c i j n e x y
        exact F.composition e x y
  | @symm L M p hp =>
      obtain ⟨E,hu,hm⟩ := hp
      refine ⟨fun a b n => (E a b n).symm, ?_, ?_⟩
      · intro a
        apply (E a a 0).injective
        rw [LinearEquiv.apply_symm_apply,hu]
      · intro a b c i j n e x y
        apply (E a c n).injective
        simp only [LinearEquiv.apply_symm_apply,hm]
  | @trans L M N p q hp hq =>
      obtain ⟨E,hu,hm⟩ := hp
      obtain ⟨G,gu,gm⟩ := hq
      refine ⟨fun a b n => (E a b n).trans (G a b n), ?_, ?_⟩
      · intro a
        change G a a 0 (E a a 0 (L.ident a)) = N.ident a
        rw [hu,gu]
      · intro a b c i j n e x y
        change G a c n (E a c n (L.comp e x y)) =
          N.comp e (G b c i (E b c i x)) (G a b j (E a b j y))
        rw [hm,gm]

#print axioms Path.signedCohomologyComparison21
end HigherReconstruction.PointRecovery.Morita.Table

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open SYStalk.OmegaCup31
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} {b : I → P k I}
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R)

theorem actualOriginalRightSameCarry_signedCohomology21 (hb : Splits F b)
    (qR : Route ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)) (T₀).supported)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj) (Y : (T₀).supported.Obj) (hZ : qR.carries Z Y)
    (hK : qR.carries ⟨nativeAllKoszulPrintedPointLabel31 hb,Table.Hull.base⟩
      (Singularity.supportedResidueLabel31 (T₀))) :
    let X : Bool → ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj := fun a =>
      if a then Z else ⟨nativeAllKoszulPrintedPointLabel31 hb,Table.Hull.base⟩
    let V : Bool → (T₀).supported.Obj := fun a =>
      if a then Y else Singularity.supportedResidueLabel31 (T₀)
    Table.SignedCohomologyComparison21 (((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).dg.full X) ((T₀).supported.dg.full V) := by
  let X : Bool → ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj := fun a =>
    if a then Z else ⟨nativeAllKoszulPrintedPointLabel31 hb,Table.Hull.base⟩
  let V : Bool → (T₀).supported.Obj := fun a =>
    if a then Y else Singularity.supportedResidueLabel31 (T₀)
  have h : ∀ a, qR.carries (X a) (V a) := by
    intro a
    cases a
    · exact hK
    · exact hZ
  exact (qR.restrict X V h).signedCohomologyComparison21

#print axioms actualOriginalRightSameCarry_signedCohomology21

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
