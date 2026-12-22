import HigherReconstruction.DiagonalBRTVCWOmegaFixedHomAfterPerf31
import HigherReconstruction.DiagonalBRTVSelectedCommonPerfInverse31
import HigherReconstruction.DiagonalBRTVCWSelectedNativeTwoSidedHZero31

/-! Evaluate the same common qPerf selected inverse on the identity
of the original source. The two object transports are the actual
strict qAc/qPerf lift identities, assembled as a natural isomorphism.
There is no arbitrary linear comparison or original-S projection. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SelectedSYNativeInverse31
open CategoryTheory BoundedCoh StalkBounded
open DiagonalTower (Chain)
open DiagonalClasses (H cls onH)
open BoundedSingularHom (cochain thetaCycle CW73FirstDerivedHomInvariant31)
open BoundedSingularPre (preFullChain nativeSYFixedHomH31 nativeSYFixedHomH_afterAc31
  nativeSYFixedHomH_afterAc_inverts31 nativeSYFixedHomH_afterPerf31 nativeSYFixedHomH_inverts_quasi31)
open BoundedQuotient (selectedNativeCone31_perfect_actual selectedCommonPerfIso31 selectedCommonPerfIso31_hom)
open SelectedFirstLocalization (selectedArrow selectedAc)
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

def nativeSYFixedHomH_afterPerf_facIso31 (T : BoundedCoh R) (q : ℤ)
    (hCW : CW73FirstDerivedHomInvariant31 k R) :
    ((qAc R ⋙ qPerf31 R) ⋙ nativeSYFixedHomH_afterPerf31 k T q hCW) ≅
      nativeSYFixedHomH31 k T (q+1) := by
  apply eqToIso
  let U := nativeSYFixedHomH_afterAc31 k T q hCW
  have eP : qPerf31 R ⋙ nativeSYFixedHomH_afterPerf31 k T q hCW = U :=
    qPerf_lift_fac31 U (nativeSYFixedHomH_afterAc_inverts31 k T q hCW)
  have eA : qAc R ⋙ U = nativeSYFixedHomH31 k T (q+1) :=
    qAc_lift_fac (nativeSYFixedHomH31 k T (q+1)) (nativeSYFixedHomH_inverts_quasi31 k T q hCW)
  change qAc R ⋙ (qPerf31 R ⋙ nativeSYFixedHomH_afterPerf31 k T q hCW) = _
  exact (congrArg (fun F => qAc R ⋙ F) eP).trans eA

variable [IsLocalRing R] {I : Type u} [Fintype I] {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
local notation "A₀" => object (s.cokernel (point hb))
local notation "B₀" => object (Coh.residue R)

include h in
def selectedSYQPerfDisplayedIso31
    (hCW : CW73FirstDerivedHomInvariant31 k R) (hF : F ≠ 0) :
    ModuleCat.of k (H (cochain k B₀ A₀) 0) ≅ ModuleCat.of k (H (cochain k A₀ A₀) 0) :=
  let G := nativeSYFixedHomH_afterPerf31 k A₀ (-1) hCW
  let e := selectedCommonPerfIso31 k s h hb (selectedNativeCone31_perfect_actual k s h hb hF)
  let η := nativeSYFixedHomH_afterPerf_facIso31 k A₀ (-1) hCW
  (((η.app A₀).symm.trans (G.mapIso e)).trans (η.app B₀)).unop

theorem selectedSYQPerfDisplayed_hom31
    (hCW : CW73FirstDerivedHomInvariant31 k R) (hF : F ≠ 0) :
    (selectedSYQPerfDisplayedIso31 k s h hb hCW hF).hom =
      ModuleCat.ofHom (onH (preFullChain k (A:=A₀) (B:=B₀) (C:=A₀) (selectedArrow s h hb)) 0) := by
  let G := nativeSYFixedHomH_afterPerf31 k A₀ (-1) hCW
  let F₀ := nativeSYFixedHomH31 k A₀ ((-1 : ℤ)+1)
  let P₀ := qAc R ⋙ qPerf31 R
  let hK := selectedNativeCone31_perfect_actual k s h hb hF
  let e := selectedCommonPerfIso31 k s h hb hK
  let η := nativeSYFixedHomH_afterPerf_facIso31 k A₀ (-1) hCW
  let f := selectedArrow s h hb
  have he : e.hom = P₀.map f := selectedCommonPerfIso31_hom k s h hb hK
  have hh : ((η.app A₀).inv ≫ G.map e.hom) ≫ (η.app B₀).hom = F₀.map f := by
    rw [Category.assoc, he]
    exact NatIso.naturality_1 η f
  exact congrArg (fun z : F₀.obj A₀ ⟶ F₀.obj B₀ => z.unop) hh

theorem selectedQPerf_nativeSY_inverse_on_identity31
    (hCW : CW73FirstDerivedHomInvariant31 k R) (hF : F ≠ 0) :
    (selectedSYQPerfDisplayedIso31 k s h hb hCW hF).inv
      (cls (cochain k A₀ A₀) 0 (thetaCycle k (A:=A₀) (B:=A₀) (Chain.id (A₀).cochain))) =
      selectedSYRightInverse31 k s h hb hCW hF := by
  let E := selectedSYQPerfDisplayedIso31 k s h hb hCW hF
  let β := selectedSYRightInverse31 k s h hb hCW hF
  let unit : H (cochain k A₀ A₀) 0 :=
    cls (cochain k A₀ A₀) 0 (thetaCycle k (A:=A₀) (B:=A₀) (Chain.id (A₀).cochain))
  have hβ : E.hom β = unit := by
    change (selectedSYQPerfDisplayedIso31 k s h hb hCW hF).hom β = unit
    rw [selectedSYQPerfDisplayed_hom31]
    exact (selectedSYTwoSidedHZero_actual31 k s h hb hCW hF).1
  change E.inv unit = β
  exact (congrArg (fun x : H (cochain k A₀ A₀) 0 => E.inv x) hβ.symm).trans
    (ModuleCat.inv_hom_apply E β)

#print axioms nativeSYFixedHomH_afterPerf_facIso31
#print axioms selectedSYQPerfDisplayedIso31
#print axioms selectedSYQPerfDisplayed_hom31
#print axioms selectedQPerf_nativeSY_inverse_on_identity31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SelectedSYNativeInverse31
end
