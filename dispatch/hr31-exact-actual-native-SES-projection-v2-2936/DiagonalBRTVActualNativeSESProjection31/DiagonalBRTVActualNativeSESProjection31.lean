import HigherReconstruction.DiagonalBRTVNativeStalkSESConeProjection31
import HigherReconstruction.DiagonalBRTVOriginalPVExactSESTest31
import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31

/-! The literal PV SES, before applying any realization into the original
S. Its first map is the actual kernel inclusion. Its cone projects by a
native quasi-isomorphism to the residue stalk, and the comparison of
target-in to that projection is exactly the original ordinary alpha. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
open CategoryTheory
open D5Contact.Formal.Geometry FormalDiagonalHessian IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV
open FiniteQuotient
open BoundedCoh
open SYStalk.StalkBounded
open DiagonalTower (Chain Cochain)
variable {k R : Type} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {J : Type} [Fintype J] {w : P k J} {b : J → P k J}
variable (s : Fibre k R w) (h : w ∈ IsLocalRing.maximalIdeal (P k J)^2)
variable (hb : DiagonalMixed.Splits w b)

local notation "Kα" => actualOriginalPVKernelCoh31 s h hb
local notation "Cα" => s.cokernel (PointRecovery.point hb)
local notation "Rα" => Coh.residue R

private theorem alpha_kernel_inclusion_zero31 (x : (Kα).M) :
    s.comparison h hb (actualOriginalPVKernelInclusionR31 s h hb x) = 0 :=
  x.property

def actualNativeSESInclusion31 : object Kα ⟶ object Cα :=
  SYStalk.StalkComplex.morphism (M:=Kα) (N:=Cα) (actualOriginalPVKernelInclusionR31 s h hb)

def actualNativeSESProjection31 :
    chainCone31 (actualNativeSESInclusion31 s h hb) ⟶ object Rα :=
  ordinaryStalkConeProjection31 (A:=Kα) (B:=Cα) (C:=Rα)
    (actualOriginalPVKernelInclusionR31 s h hb) (s.comparison h hb)
    (alpha_kernel_inclusion_zero31 s h hb)

theorem actualNativeSESProjection_quasi31 :
    (quasiIso R) (actualNativeSESProjection31 s h hb) := by
  exact ordinaryStalkConeProjection_quasi31 (A:=Kα) (B:=Cα) (C:=Rα)
    (actualOriginalPVKernelInclusionR31 s h hb) (s.comparison h hb)
    (alpha_kernel_inclusion_zero31 s h hb) Subtype.val_injective
    (s.comparison_onto h hb) (fun x hx => ⟨⟨x,hx⟩,rfl⟩)

def actualNativeSESIntoCone31 :
    object Cα ⟶ chainCone31 (actualNativeSESInclusion31 s h hb) :=
  let f := ofChain (A:=object Kα) (B:=object Cα) (actualNativeSESInclusion31 s h hb)
  chainFromCycle (NativeCone31.targetIn f.val f.property)
    (NativeCone31.targetIn_closed f.val f.property)

omit [IsLocalRing R] in
private theorem chain_eq_of_degree_maps31 {A B : Cochain.{0,0} R} {f g : Chain A B}
    (e : f.app = g.app) : f = g := by
  cases f with
  | mk fa fc =>
    cases g with
    | mk ga gc =>
      change fa = ga at e
      subst ga
      rfl

theorem actualNativeSESProjection_comp31 :
    actualNativeSESIntoCone31 s h hb ≫ actualNativeSESProjection31 s h hb =
      SYStalk.SelectedFirstLocalization.selectedArrow s h hb := by
  apply chain_eq_of_degree_maps31
  funext n
  apply LinearMap.ext
  intro x
  exact ordinaryStalkConeProjection_target31 (A:=Kα) (B:=Cα) (C:=Rα)
    (actualOriginalPVKernelInclusionR31 s h hb) (s.comparison h hb)
    (alpha_kernel_inclusion_zero31 s h hb) n x

def actualNativeSESFirstDerivedIso31 :
    (qAc R).obj (chainCone31 (actualNativeSESInclusion31 s h hb)) ≅ (qAc R).obj (object Rα) := by
  let f := actualNativeSESProjection31 s h hb
  letI : IsIso ((qAc R).map f) := qAc_inverts (R:=R) f (actualNativeSESProjection_quasi31 s h hb)
  exact asIso ((qAc R).map f)

theorem actualNativeSESFirstDerivedIso_hom31 :
    (actualNativeSESFirstDerivedIso31 s h hb).hom =
      (qAc R).map (actualNativeSESProjection31 s h hb) := rfl

theorem actualNativeSESFirstDerivedComp31 :
    (qAc R).map (actualNativeSESIntoCone31 s h hb) ≫
      (actualNativeSESFirstDerivedIso31 s h hb).hom =
        SYStalk.SelectedFirstLocalization.selectedAc s h hb := by
  change (qAc R).map (actualNativeSESIntoCone31 s h hb) ≫
    (qAc R).map (actualNativeSESProjection31 s h hb) =
      (qAc R).map (SYStalk.SelectedFirstLocalization.selectedArrow s h hb)
  rw [← Functor.map_comp, actualNativeSESProjection_comp31]

#print axioms actualNativeSESInclusion31
#print axioms actualNativeSESProjection31
#print axioms actualNativeSESProjection_quasi31
#print axioms actualNativeSESIntoCone31
#print axioms actualNativeSESProjection_comp31
#print axioms actualNativeSESFirstDerivedIso31
#print axioms actualNativeSESFirstDerivedIso_hom31
#print axioms actualNativeSESFirstDerivedComp31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
end
