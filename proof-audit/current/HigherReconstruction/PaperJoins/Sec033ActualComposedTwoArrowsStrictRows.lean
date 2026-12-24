import HigherReconstruction.PaperJoins.Sec033ActualMarkedReverseReadingsAndTerms
import HigherReconstruction.PaperJoins.Sec033ActualBarSourceRelabel
import HigherReconstruction.HHBarKoszulSmith
import HigherReconstruction.OddRoofGaugeUnit

/-! Exact unit on the source of the same two-arrow common model. The
right-hand target is the original N.arrow composed with the actual
relative minimal isomorphism. Its unit remains the physical identity
operator, not a chosen cohomology representative. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
open DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.HExt Characteristic.K.HExt.KoszulModel
open Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open BarNormalizedDefect Characteristic.Unfold
open scoped Classical
variable {k A B C I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1000000
set_option maxRecDepth 3300

theorem sourceUnital_relabel33 (e : A≃B) (g : B→ℤ) (u : B) (m : Ops k B)
    (hu : Unital g u m) : Unital (g∘e) (e.symm u) (opsRelabel33 e m) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · change g (e (e.symm u))= -1
    rw [e.apply_symm_apply,hu.degree]
  · simp [opsRelabel33,hu.closed]
  · intro a
    change (Finsupp.domLCongr e.symm : Letters k B ≃ₗ[k] Letters k A) (m [e (e.symm u),e a]) = _
    rw [e.apply_symm_apply,hu.left,map_neg,Finsupp.domLCongr_single,e.symm_apply_apply]
  · intro a
    change (Finsupp.domLCongr e.symm : Letters k B ≃ₗ[k] Letters k A) (m [e a,e (e.symm u)])=_
    rw [e.apply_symm_apply,hu.right,map_smul,Finsupp.domLCongr_single,e.symm_apply_apply]
    rfl
  · intro w hw hn
    change (Finsupp.domLCongr e.symm : Letters k B ≃ₗ[k] Letters k A) (m (w.map e))=0
    have h : u∈w.map e := List.mem_map.mpr ⟨_,hw,e.apply_symm_apply u⟩
    rw [hu.higher _ h (by simpa only [List.length_map] using hn),map_zero]

variable {g : A→ℤ} {h : B→ℤ} {m : Ops k A} {r : Ops k B}
    (E : Route g h m r) (f : List B→Letters k C) {u : A} {v : B}

theorem before_unit_value33 (st : Strict u v E.terms) :
    E.before f [u] = f [v] := by
  have he : E.e (word [u])=word [v] := by
    change E.e.toLinearMap (word [u])=_
    rw [←E.expansion,expand_singleton,st.unit,letter_single,one_smul]
  rw [Route.before,he,←LinearMap.comp_apply,corestrict_expand,taylor_word]

theorem before_higher_unit_zero33 (st : Strict u v E.terms)
    (hf : ∀ w,v∈w → 2≤w.length → f w=0) (w : List A) (hw : u∈w) (hn : 2≤w.length) :
    E.before f w=0 := by
  have he : expand E.terms (word w)∈Degenerate k v :=
    expand_preserves_degenerate E.terms st.higher st.unit (supported_word ⟨hw,hn⟩)
  have H : taylor f (expand E.terms (word w))=0 := by
    apply linear_kill _ (P := fun w=>v∈w ∧ 2≤w.length) _ he
    intro w hw
    rw [taylor_word]
    cases w with
    | nil => simp at hw
    | cons a r => exact hf _ hw.1 hw.2
  change corestrict (expand f (E.e.toLinearMap (word w)))=0
  rw [←E.expansion]
  change (corestrict.comp (expand f)) (expand E.terms (word w))=0
  rw [corestrict_expand]
  exact H

variable {b : I→P k I} {d : Bool}
theorem compose_readings_strict33 (N : KoszulModel.Minimal b d h r)
    (hv : Characteristic.K.HExt.Unary.Monomial.Graph.WithUnit v N) (st : Strict u v E.terms) :
    ActualOutStrict33 u (Reverse.readings (N.arrow.compose E)) := by
  have hv' : v∈(E.terms [u]).support := by rw [st.unit]; simp
  have hgrade : h v=degree g [u] := E.graded _ (by simp) _ hv'
  have gunit : g u=h v := by simpa [BarTriangular.degree] using hgrade.symm
  have nd : degree g [u]+1=degree h [v]+1 := by simp [BarTriangular.degree,gunit]
  constructor
  · change decode b d (degree g [u]+1) (E.before N.arrow.f [u])=(1,0)
    rw [nd,before_unit_value33 E N.arrow.f st]
    exact (Reverse.readings_strict33 N v hv).1
  · intro w hw hn
    change decode b d (degree g w+1) (E.before N.arrow.f w)=0
    rw [before_higher_unit_zero33 E N.arrow.f st hv.normalized _ hw hn,map_zero]

#print axioms sourceUnital_relabel33
#print axioms before_unit_value33
#print axioms before_higher_unit_zero33
#print axioms compose_readings_strict33
end HigherReconstruction.ContactDescent.Small.Bridge
