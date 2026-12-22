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
open BoundedSingularPre (preFullChain nativeSYFixedHomH31 nativeSYFixedHomH31_map nativeSYFixedHomH_afterAc31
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

/-- Isolate the one ordinary naturality calculation at abstract objects;
the two functors and the actual common iso are still supplied below. -/
private theorem selected_conjugated_hom_core31 {X Q Y : Type*}
    [Category X] [Category Q] [Category Y]
    (L : X ⥤ Q) (G : Q ⥤ Y) (P : X ⥤ Y) (η : L ⋙ G ≅ P)
    {A B : X} (e : L.obj A ≅ L.obj B) (f : A ⟶ B) (he : e.hom = L.map f) :
    (((η.app A).symm.trans (G.mapIso e)).trans (η.app B)).hom = P.map f := by
  change (η.inv.app A ≫ G.map e.hom) ≫ η.hom.app B = _
  rw [Category.assoc,he]
  exact NatIso.naturality_1 η f

private theorem selected_module_inverse_apply_core31 {X Y : Type u}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (e : ModuleCat.of k X ≅ ModuleCat.of k Y) (x : X) (y : Y) (h : e.hom.hom x = y) :
    e.inv.hom y = x :=
  (congrArg (fun z : Y => e.inv.hom z) h.symm).trans (ModuleCat.inv_hom_apply e x)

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

def selectedSYActualPre31 :
    H (cochain k B₀ A₀) 0 →ₗ[k] H (cochain k A₀ A₀) 0 :=
  onH (preFullChain k (A:=A₀) (B:=B₀) (C:=A₀) (selectedArrow s h hb)) 0

theorem selectedSYQPerfDisplayed_hom31
    (hCW : CW73FirstDerivedHomInvariant31 k R) (hF : F ≠ 0) :
    (selectedSYQPerfDisplayedIso31 k s h hb hCW hF).hom =
      ModuleCat.ofHom (selectedSYActualPre31 k s h hb) := by
  let G : SecondDerived31 R ⥤ (ModuleCat.{u} k)ᵒᵖ := nativeSYFixedHomH_afterPerf31 k A₀ (-1) hCW
  let F₀ : BoundedCoh R ⥤ (ModuleCat.{u} k)ᵒᵖ := nativeSYFixedHomH31 k A₀ ((-1 : ℤ)+1)
  let P₀ : BoundedCoh R ⥤ SecondDerived31 R := qAc R ⋙ qPerf31 R
  let hK := selectedNativeCone31_perfect_actual k s h hb hF
  let e : P₀.obj A₀ ≅ P₀.obj B₀ := selectedCommonPerfIso31 k s h hb hK
  let η : P₀ ⋙ G ≅ F₀ := nativeSYFixedHomH_afterPerf_facIso31 k A₀ (-1) hCW
  let f : A₀ ⟶ B₀ := selectedArrow s h hb
  have he : e.hom = P₀.map f := selectedCommonPerfIso31_hom k s h hb hK
  have hh := selected_conjugated_hom_core31 P₀ G F₀ η e f he
  have hf : F₀.map f = (ModuleCat.ofHom (selectedSYActualPre31 k s h hb)).op :=
    nativeSYFixedHomH31_map k A₀ ((-1 : ℤ)+1) f
  exact congrArg (fun z : F₀.obj A₀ ⟶ F₀.obj B₀ => z.unop) (hh.trans hf)

def selectedSYQPerfInvLinear31 (hCW : CW73FirstDerivedHomInvariant31 k R) (hF : F ≠ 0) :
    H (cochain k A₀ A₀) 0 →ₗ[k] H (cochain k B₀ A₀) 0 :=
  (selectedSYQPerfDisplayedIso31 k s h hb hCW hF).inv.hom

def selectedSYIdentityClass31 :
    H (cochain k A₀ A₀) 0 :=
  cls (cochain k A₀ A₀) 0 (thetaCycle k (A:=A₀) (B:=A₀) (Chain.id (A₀).cochain))

theorem selectedQPerf_nativeSY_inverse_on_identity31
    (hCW : CW73FirstDerivedHomInvariant31 k R) (hF : F ≠ 0) :
    selectedSYQPerfInvLinear31 k s h hb hCW hF (selectedSYIdentityClass31 k s hb) =
      selectedSYRightInverse31 k s h hb hCW hF := by
  let E := selectedSYQPerfDisplayedIso31 k s h hb hCW hF
  let β := selectedSYRightInverse31 k s h hb hCW hF
  let unit := selectedSYIdentityClass31 k s hb
  have hpre : selectedSYActualPre31 k s h hb β = unit :=
    (selectedSYTwoSidedHZero_actual31 k s h hb hCW hF).1
  have hhom : E.hom = ModuleCat.ofHom (selectedSYActualPre31 k s h hb) :=
    selectedSYQPerfDisplayed_hom31 k s h hb hCW hF
  exact selected_module_inverse_apply_core31 k E β unit
    ((congrArg (fun z => ModuleCat.Hom.hom z β) hhom).trans hpre)

#print axioms nativeSYFixedHomH_afterPerf_facIso31
#print axioms selectedSYQPerfDisplayedIso31
#print axioms selectedSYQPerfDisplayed_hom31
#print axioms selectedQPerf_nativeSY_inverse_on_identity31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SelectedSYNativeInverse31
end
