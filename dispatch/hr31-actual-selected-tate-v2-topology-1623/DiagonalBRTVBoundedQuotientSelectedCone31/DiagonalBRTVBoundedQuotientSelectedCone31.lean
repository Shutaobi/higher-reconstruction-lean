import HigherReconstruction.DiagonalBRTVBoundedQuotientConeInverse31

/-! The object used here is the actual two-term cone of the exact
Fibre.comparison. The membership premise is not inferred from an
isomorphism in an unrelated model or from ordinary surjectivity. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh CategoryTheory SYStalk.StalkBounded
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {I : Type u} [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
local notation "M₀" => s.cokernel (point hb)
local notation "N₀" => Coh.residue R

def selectedNativeCone31 : BoundedCoh R :=
  NativeCone31.cone (ordinary (s.comparison h hb)).val (ordinary (s.comparison h hb)).property

variable (K : BoundedCoh R → Prop)

def selectedWordHZeroIso31 (hC : K (selectedNativeCone31 k s h hb)) :
    (⟨object M₀⟩ : WordHZeroObj31 k K) ≅ (⟨object N₀⟩ : WordHZeroObj31 k K) := by
  let f := ordinary (s.comparison h hb)
  have hc : K (NativeCone31.cone f.val f.property) := hC
  let a : (⟨object M₀⟩ : WordHZeroObj31 k K) ⟶ (⟨object N₀⟩ : WordHZeroObj31 k K) :=
    nativeConeForwardClass31 k K (A:=object M₀) (B:=object N₀) f.val f.property
  let g : (⟨object N₀⟩ : WordHZeroObj31 k K) ⟶ (⟨object M₀⟩ : WordHZeroObj31 k K) :=
    nativeConeInverseClass31 k K (A:=object M₀) (B:=object N₀) f.val f.property hc
  refine ⟨a,g,?_,?_⟩
  · change wordHZeroComp31 k K (object M₀) (object N₀) (object M₀) g a =
      wordHZeroIdentity31 k K (object M₀)
    exact nativeConeInverse_left31 k K (A:=object M₀) (B:=object N₀) f.val f.property hc
  · change wordHZeroComp31 k K (object N₀) (object M₀) (object N₀) a g =
      wordHZeroIdentity31 k K (object N₀)
    exact nativeConeInverse_right31 k K (A:=object M₀) (B:=object N₀) f.val f.property hc

theorem selectedWordHZeroIso31_hom (hC : K (selectedNativeCone31 k s h hb)) :
    (selectedWordHZeroIso31 k s h hb K hC).hom =
      (show (⟨object M₀⟩ : WordHZeroObj31 k K) ⟶ (⟨object N₀⟩ : WordHZeroObj31 k K) from
        selectedWordHZero31 k K s h hb) := rfl

theorem selectedWordHZero31_isIso_of_cone (hC : K (selectedNativeCone31 k s h hb)) :
    IsIso (show (⟨object M₀⟩ : WordHZeroObj31 k K) ⟶ (⟨object N₀⟩ : WordHZeroObj31 k K) from
      selectedWordHZero31 k K s h hb) :=
  wordHZeroOrdinary31_isIso_of_cone k K (s.comparison h hb) hC

#print axioms selectedNativeCone31
#print axioms selectedWordHZeroIso31
#print axioms selectedWordHZeroIso31_hom
#print axioms selectedWordHZero31_isIso_of_cone
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
