import HigherReconstruction.PaperJoins.Sec033ActualBarSourceRelabel
import HigherReconstruction.PaperJoins.Sec033ActualDegreeLabelPeriodReindex
import HigherReconstruction.PaperJoins.Sec033ActualMarkedReverseReadingsAndTerms

/-! Reindex the original arrow, not its homology only, on the unchanged
integer-graded label set. The cohomology test transports by the same
finite supported basis bijection and retains its inverse. -/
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
open Characteristic.Unfold
open scoped Classical
variable {k A B C I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

theorem unary_relabel33 (e : A≃B) (f : List B→Letters k C)
    (x : Letters k A) :
    unary (fun v=>f (v.map e)) x = unary f ((Finsupp.domLCongr e : Letters k A ≃ₗ[k] Letters k B) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single a r =>
    rw [Finsupp.domLCongr_single]
    change (Finsupp.linearCombination k (fun a => f ([a].map e))) (Finsupp.single a r) =
      (Finsupp.linearCombination k (fun b => f [b])) (Finsupp.single (e a) r)
    simp only [Finsupp.linearCombination_single,List.map_cons,List.map_nil]

theorem fibre_relabel33 (e : A≃B) (g : B→ℤ) (n : ℤ)
    (x : Letters k A) (hx : x∈Fiber k (g∘e) n) :
    (Finsupp.domLCongr e : Letters k A ≃ₗ[k] Letters k B) x∈Fiber k g n := by
  apply fiber_iff.mpr
  intro z hz
  have hc := Finsupp.mem_support_iff.mp hz
  change x (e.symm z) ≠ 0 at hc
  have h := fiber_iff.mp hx (e.symm z) (Finsupp.mem_support_iff.mpr hc)
  change g (e (e.symm z)) = n at h
  rwa [e.apply_symm_apply] at h

theorem fibre_unrelabel33 (e : A≃B) (g : B→ℤ) (n : ℤ)
    (x : Letters k B) (hx : x∈Fiber k g n) :
    (Finsupp.domLCongr e.symm : Letters k B ≃ₗ[k] Letters k A) x∈Fiber k (g∘e) n := by
  apply fiber_iff.mpr
  intro z hz
  have hc := Finsupp.mem_support_iff.mp hz
  change x (e z) ≠ 0 at hc
  exact fiber_iff.mp hx (e z) (Finsupp.mem_support_iff.mpr hc)

variable {b : I → P k I} {d : Bool} {g : B→ℤ} {m : Ops k B}
    (U : KoszulModel.Arrow b d g m)

def arrowRelabel33 (e : A≃B) : KoszulModel.Arrow b d (g∘e) (opsRelabel33 e m) where
  f w := U.f (w.map e)
  empty := U.empty
  grade w hw a ha := by
    rw [degree_label33]
    apply U.grade _ _ _ ha
    intro h
    cases w with
    | nil => exact hw rfl
    | cons x xs => simp at h
  chain := by
    apply ext_word
    intro w
    rw [LinearMap.comp_apply,LinearMap.comp_apply,expand_relabel_all33,
      labelInsertion_all33,labelWord_word33,expand_relabel_word33]
    exact LinearMap.congr_fun U.chain (word (w.map e))
  qi n := by
    constructor
    · intro x hx
      rw [unary_relabel33]
      exact (U.qi n).toCycle _ (fibre_relabel33 e g _ x hx)
    · intro x hx y hy h
      rw [unary_relabel33] at h
      apply (Finsupp.domLCongr e : Letters k A ≃ₗ[k] Letters k B).injective
      rw [map_zero]
      exact (U.qi n).reflect _ (fibre_relabel33 e g _ x hx) y hy h
    · intro y hy cy
      obtain ⟨x,hx,z,hz,e'⟩ := (U.qi n).onto _ hy cy
      refine ⟨(Finsupp.domLCongr e.symm : Letters k B ≃ₗ[k] Letters k A) x,fibre_unrelabel33 e g _ x hx,z,hz,?_⟩
      rw [unary_relabel33]
      have H : (Finsupp.domLCongr e : Letters k A ≃ₗ[k] Letters k B)
          ((Finsupp.domLCongr e.symm : Letters k B ≃ₗ[k] Letters k A) x)=x := by
        ext b
        change x (e (e.symm b)) = x b
        rw [e.apply_symm_apply]
      rw [H]
      exact e'

theorem readings_arrowRelabel33 (e : A≃B) (w : List A) :
    Reverse.readings (arrowRelabel33 U e) w=Reverse.readings U (w.map e) := by
  change decode b d (degree (g∘e) w+1) (U.f (w.map e)) =
    decode b d (degree g (w.map e)+1) (U.f (w.map e))
  rw [degree_label33]

variable {S : Type} (h : S→ℤ) {m₀ : Ops k (S×ℤ)}

theorem reindexedSourcePeriod33 (mb : RelativePeriodArray33 (factor d) m₀) :
    MarkedSourceRows33 (actualDegreeLabelShift33 d h)
      (opsRelabel33 (actualDegreeLabelEquiv33 d h) m₀) := by
  intro p l r a
  change (Finsupp.domLCongr (actualDegreeLabelEquiv33 d h).symm :
    Letters k (S×ℤ) ≃ₗ[k] Letters k (Sigma (ActualDegreeLabel33 d h)))
    (m₀ ((l++actualDegreeLabelShift33 d h p a::r).map (actualDegreeLabelEquiv33 d h))) =
      Finsupp.lmapDomain k k (actualDegreeLabelShift33 d h p)
        ((Finsupp.domLCongr (actualDegreeLabelEquiv33 d h).symm :
           Letters k (S×ℤ) ≃ₗ[k] Letters k (Sigma (ActualDegreeLabel33 d h)))
          (m₀ ((l++a::r).map (actualDegreeLabelEquiv33 d h))))
  simp only [List.map_append,List.map_cons,actualDegreeLabelShift_value33]
  rw [mb,actualDegreeLabelShift_relabel33]

theorem reindexedArrowPeriod33
    (V : KoszulModel.Arrow b d (wt d h) m₀)
    (vb : RelativePeriodArray33 (factor d) V.f) :
    MarkedActualOutRows33 (actualDegreeLabelShift33 d h)
      (Reverse.readings (arrowRelabel33 V (actualDegreeLabelEquiv33 d h))) := by
  intro p l r a
  rw [readings_arrowRelabel33,readings_arrowRelabel33]
  simp only [List.map_append,List.map_cons,actualDegreeLabelShift_value33]
  have hc : MarkedActualOutRows33
      (fun (n:ℤ) (x:S×ℤ)=>(x.1,x.2+factor d*n)) (Reverse.readings V) :=
    Reverse.readings_period33 V _ (by
      intro n x
      have he : Characteristic.Unfold.step d*factor d=2 := by cases d <;> rfl
      change h x.1+Characteristic.Unfold.step d*(x.2+factor d*n) =
        h x.1+Characteristic.Unfold.step d*x.2+2*n
      rw [mul_add,←mul_assoc,he]
      omega)
      (by intro n l r x; exact vb l r x.1 x.2 n)
  exact hc p _ _ _

theorem reindexedStrictRows33 (e : A≃B) (u : B)
    (hu : ActualOutStrict33 u (Reverse.readings U)) :
    ActualOutStrict33 (e.symm u) (Reverse.readings (arrowRelabel33 U e)) := by
  constructor
  · rw [readings_arrowRelabel33,List.map_cons,List.map_nil,e.apply_symm_apply]
    exact hu.1
  · intro w hw hn
    rw [readings_arrowRelabel33]
    apply hu.2
    · exact List.mem_map.mpr ⟨_,hw,e.apply_symm_apply u⟩
    · rwa [List.length_map]

#print axioms arrowRelabel33
#print axioms reindexedSourcePeriod33
#print axioms reindexedArrowPeriod33
#print axioms reindexedStrictRows33
end HigherReconstruction.ContactDescent.Small.Bridge
