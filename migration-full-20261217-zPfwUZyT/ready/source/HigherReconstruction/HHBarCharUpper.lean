import HigherReconstruction.HHBarCharSeen
import HigherReconstruction.HHBarCharReduction

/-! Upper inclusion of Lemma 2.3, in all integer degrees, for the
actual absolute resolution and actual homogeneous representatives. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalEnriched DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable [CharZero k] {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

variable (hb : Splits F b) (y : cycles ((probeH hb).c ()) 0)
    {A B : SourceEnd k I}


def Observed (T : Finset I) (A : SourceEnd k I) : Prop :=
  ∃ B, Switch F T A B ∧ Switch F T B A ∧ Seen hb y T A ∧ Seen hb y T B

theorem observed (hy : sendB hb 0 y = bUnit hb) (hm : Flow.Maximal T F)
    (hc : Clean T b) (x : cycles (DiagonalForms.complex F) n) :
    ∃ z : Form k I, constant k I z = constant k I x.val.val ∧ Observed hb y T (liftEnd F z) := by
  have hf : constantCoeff F = 0 := by
    rw [← show (∑ i, X i * b i) = F from hb,map_sum]
    simp only [map_mul,constantCoeff_X,zero_mul,Finset.sum_const_zero]
  refine represented hm x (Observed hb y T) ?_ ?_ ?_ ?_
  · exact ⟨1,Switch.one,Switch.one,Seen.one hy,Seen.one hy⟩
  · rintro A C ⟨B,u,v,a,b⟩ ⟨D,p,q,c,d⟩
    exact ⟨B+D,u.add p,v.add q,a.add c,b.add d⟩
  · rintro r A ⟨B,u,v,a,b⟩
    exact ⟨r • B,u.smul r,v.smul r,a.smul r,b.smul r⟩
  · rintro i hi A ⟨B,u,v,a,b⟩
    have q := (v.prepend hf hm i hi).neg
    rw [neg_neg] at q
    exact ⟨_,u.prepend hf hm i hi,q,b.prepend hc u i hi,(a.prepend hc v i hi).neg⟩

theorem value_central (hy : sendB hb 0 y = bUnit hb) (hm : Flow.Maximal T F)
    (hc : Clean T b) (x : cycles (DiagonalForms.complex F) n) :
    small k I (value hb (DiagonalForms.lifted F x) y).val.val ∈ central k T := by
  obtain ⟨z,hz,_,_,_,⟨X,hx,ex⟩,_⟩ := observed hb y hy hm hc x
  suffices e : small k I (value hb (DiagonalForms.lifted F x) y).val.val = small k I X by
    rw [e]; exact hx
  apply pair_at_origin
  intro f
  rw [value_actual]
  exact (entry_eq F (y.val.val f) hz.symm).trans (ex f)

variable (R : Resolution (regularL hb)) (U : Resolution ((dgAlpha hb).res R.J))
theorem upper (a : KoszulResult hb R U) (hm : Flow.Maximal T F)
    (hc : Clean T b) (h : HH hb (hochschildResolution hb R U) n) :
    ∃ (x : End k I) (w : cycles (ordinaryK b) n),
      x ∈ central k T ∧ w.val.val = includeC k I x ∧
      characteristic hb (hochschildResolution hb R U) n h = cls (ordinaryK b) n w := by
  obtain ⟨u,rfl⟩ := (a.equiv n).surjective h
  obtain ⟨x,rfl⟩ : ∃ x, cls (DiagonalForms.complex F) n x = u := ⟨_,cls_pick u⟩
  obtain ⟨z,hz⟩ := lift_unit hb
  have e := value_central hb z hz hm hc x
  obtain ⟨w,hw,he⟩ := central_class hc.1 _ e
  exact ⟨_,w,e,hw,(characteristic_koszul hb R U a x z hz).trans he⟩

#print axioms value_central
#print axioms upper
end HigherReconstruction.Characteristic.K
