import HigherReconstruction.DiagonalSelectedWholeRead
open scoped Classical
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open DiagonalTower DiagonalDGA DiagonalClasses PointRecovery.Morita
open Characteristic.Unfold Characteristic.K Characteristic.K.HExt
open Characteristic.K.HExt.KoszulModel FormalDiagonalHessian DiagonalMixed
open BarTriangular BarVariation BarCoderivation HHBarMap
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6000
variable {k A O I : Type} [Field k] [Fintype I] [DecidableEq I]
  {J : ℤ → Type} [∀ n, Fintype (J n)] {H : Incidence A O} {t : O}

/-- The actual mark in the cohomological degree zero term of a suspended
minimal table. Degree minus one is required sign/grade data. -/
def unitCell {B : Type} (g : B → ℤ) (u : B) (d : g u = -1) :
    (zeroCode k g).X 0 :=
  ⟨Finsupp.single u 1,Finsupp.single_mem_supported k _ (by simpa only [zero_sub] using d)⟩

omit [∀ n, Fintype (J n)] in
theorem cornerFirst_unit
    (P : AnchoredArrow k A (Sigma J) H t) (g : A → ℤ)
    (V : P.Valid g (susp J)) (u : Sigma J) (v : HomLabel H t t)
    (du : susp J u = -1) (dv : g v.val = -1) (hs : Strict u v P.arrow) :
    (cornerFirst P g V).app 0 (unitCell (susp J) u du) =
      unitCell (g ∘ (Subtype.val : HomLabel H t t → A)) v dv := by
  apply Subtype.ext
  change unary P.arrow (Finsupp.single u 1) = Finsupp.single v 1
  rw [unary_single,hs.unit]

theorem fullFirst_unit
    (S : SideData k I false J) {m : Ops k (Sigma J)}
    (V : S.FullValid m) (hm : ContactDescent.Small.Minimal (susp J) m)
    (j : J 0) (hs : UnitRows (⟨0,j⟩ : Sigma J) S.out) :
    (fullFirst S V hm).app 0 (unitCell (susp J) ⟨0,j⟩ rfl) = (HExt.model S.b false).u := by
  apply (dg S.b false 0).symm.injective
  apply Subtype.ext
  change ((dg S.b false 0).symm (dg S.b false 0
      ((fullArrow S V hm).first 0 (unitCell (susp J) ⟨0,j⟩ rfl)))).val =
      ((dg S.b false 0).symm (HExt.model S.b false).u).val
  rw [LinearEquiv.symm_apply_apply,Arrow.first_apply]
  change unary (Bridge.terms V.morphism) (Finsupp.single ⟨0,j⟩ 1) =
      Bridge.encode S.b false 0 (HExt.model S.b false).u
  rw [unary_single,Bridge.singleton V.morphism hm]
  apply congrArg (Bridge.encode S.b false 0)
  apply into_inj S.b false 0
  rw [(V.morphism.cycle_exists hm 0 j).choose_spec,hs.1]
  exact (into_unit S.b false).symm

#print axioms cornerFirst_unit
#print axioms fullFirst_unit
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
