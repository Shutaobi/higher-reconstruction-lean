import D5ActualAffineEndCoverClosed
import D5ActualAtlasEndGlueWithinNatural

/-! The End action on Γ(W,T) for a genuine affine cut W is exactly
the kernel of the difference on its actual common covering charts.
The construction glues a natural local End of the same sheaf below W. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {T : X.Modules} {I : Type v} {W : X.Opens}
variable {B : Type u} [CommRing B]

theorem nativeActualAffineEndCoverEntry_injective
    (D : NativeOriginalAtlasOverlapData T W W)
    (a : B →+* chartRing (⊤ : X.Opens)) (U : I → X.Opens) (hU : ∀ i, U i ≤ W)
    (cover : W ≤ ⨆ i, U i) :
    Function.Injective (nativeActualAffineEndCoverEntry D a U hU) := by
  intro f g equal
  apply LinearMap.ext
  intro x
  let F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X) := ⟨T.val.presheaf, T.isSheaf⟩
  refine F.eq_of_locally_eq' U W (fun i => homOfLE (hU i)) cover (f x) (g x) ?_
  intro i
  let r := nativeActualSectionsRestriction W (U i) (hU i) T
  exact (D.chartEndRestrictLinear_reads a (hU i) f x).symm.trans
    ((LinearMap.congr_fun (congrFun equal i) (r x)).trans
      (D.chartEndRestrictLinear_reads a (hU i) g x))

theorem nativeActualAffineEndCoverEntry_exact
    (D : NativeOriginalAtlasOverlapData T W W)
    (a : B →+* chartRing (⊤ : X.Opens)) (U : I → X.Opens) (hU : ∀ i, U i ≤ W)
    (cover : W ≤ ⨆ i, U i)
    (C : ∀ i, NativeOriginalAtlasOverlapData T (U i) (U i))
    (overlap : ∀ i j, NativeOriginalAtlasOverlapData T (U i) (U j)) :
    Function.Exact (nativeActualAffineEndCoverEntry D a U hU)
      (nativeActualAffineEndCoverDifference a U C) := by
  intro f
  constructor
  · intro closed
    let P := nativeActualAffineEndCoverLocalFamily U C f
    let agree := nativeActualAffineEndCoverLocalFamily_agree a U C overlap f closed
    let L := nativeActualAtlasEnd_gluedWithin W U cover T P agree
    let l := L.on W le_rfl
    refine ⟨l, funext fun i => ?_⟩
    apply LinearMap.ext
    intro x
    let Q := D.chartEndFromTop l
    have compare := D.localEnd_agreeAt_of_top Q.val L Q.property (U i) (hU i)
    calc
      _ = L.on (U i) (hU i) x := LinearMap.congr_fun compare x
      _ = (P i).on (U i) le_rfl x :=
        nativeActualAtlasEnd_gluedWithin_restrict W U cover T P agree i (U i) (hU i) le_rfl x
      _ = f i x := LinearMap.congr_fun ((C i).chartEndFromTop (f i)).property x
  · rintro ⟨f, rfl⟩
    funext p
    rw [nativeActualAffineEndCoverDifference_apply, nativeActualAffineEndCoverEntry_apply,
      nativeActualAffineEndCoverEntry_apply]
    apply sub_eq_zero.mpr
    exact (D.chartEndRestrictLinear_comp (C p.1) a (hU p.1) inf_le_left f).trans
      (D.chartEndRestrictLinear_comp (C p.2) a (hU p.2) inf_le_right f).symm

#print axioms nativeActualAffineEndCoverEntry_injective
#print axioms nativeActualAffineEndCoverEntry_exact
end HigherReconstruction.D5ActualAffine
end
