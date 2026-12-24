import HigherReconstruction.PaperJoins.Sec031ActualCompletedOddTaylorWithFullRestrictionAndSourceKoszul
import HigherReconstruction.PaperJoins.Sec031ActualOddLinearIntegralLiftPreservesEveryEvenWeight
import HigherReconstruction.PaperJoins.Sec031OriginalOddMoveWithActualPhysicalCut
import HigherReconstruction.OddRoofDRSelected
import HigherReconstruction.OddRoofSymPolynomial
import HigherReconstruction.HHAngularCFApplication
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.HHBarMap HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open PolyComparison PolyComparison.Flow
open scoped Classical BigOperators
universe u
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]
set_option maxHeartbeats 800000

private def cardinalAtPhysicalUnit1240 {k : Type} [Field k] (d : ℕ) (j : Fin (d+1)) (z : k) : k :=
  ∏ h : Fin (d+1), if h=j then 1 else (z-(h.val:k))/((j.val:k)-(h.val:k))

private theorem generic_cardinal_zero_at_unit1240 {k : Type} [Field k] (d : ℕ) (j : Fin (d+1))
    (h : j ≠ 0) : cardinalAtPhysicalUnit1240 d j (0:k)=0 := by
  classical
  unfold cardinalAtPhysicalUnit1240
  apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (d+1)))
  simp [Ne.symm h]

/-- Strict units for every normalized complete cochain, not just the prior positive graph keys. -/
theorem actualArityLinearOddLiftPreservesHonestStrictUnit31 (P : Palette k I) (n : ℕ)
    (U : Arrays P) (good : norm (P.u,0) U) : norm (P.u,0) (originalOddIntegralExtensionL31 P n U) := by
  classical
  intro w hw
  let d := 2*(n-1)+w.length
  let z (a : Fin w.length) : k := (((w.get a).2 % 2 : ℤ):k)/2
  let t (v : Fin w.length → Fin (d+1)) (a : Fin w.length) : ℤ :=
    (w.get a).2 / 2 + ((v a).val:ℤ)
  let weight (v : Fin w.length → Fin (d+1)) := ∏ a,cardinalAtPhysicalUnit1240 d (v a) (z a)
  let row (v : Fin w.length → Fin (d+1)) := Finsupp.lmapDomain k k
    (fun q : E P => (q.1,2*q.2+(w.map Prod.snd).sum-2*(∑ a,t v a)))
    (U (List.ofFn fun a => ((w.get a).1,t v a)))
  obtain ⟨a,ha⟩ := List.get_of_mem hw
  change originalOddInterpolationReadL31 P n w U=0
  unfold originalOddInterpolationReadL31
  dsimp only
  split
  next _ =>
    have hu : (P.u,0) ∈ w.map (fun q : E P => (q.1,q.2/2)) := by
      exact List.mem_map.mpr ⟨(P.u,0),hw,by simp⟩
    change Finsupp.lmapDomain k k _ (U (w.map (fun q : E P => (q.1,q.2/2)))) = 0
    rw [good _ hu,map_zero]
  next _ =>
    simp only [LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
    change _ • (∑ v : Fin w.length → Fin (d+1), weight v • row v) = 0
    suffices h : (∑ v : Fin w.length → Fin (d+1), weight v • row v) = 0 by
      rw [h,smul_zero]
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : v a = 0
    · have hu : (P.u,0) ∈ List.ofFn (fun b => ((w.get b).1,t v b)) := by
        refine List.mem_ofFn.mpr ⟨a, ?_⟩
        change ((w.get a).1, (w.get a).2/2 + ((v a).val:ℤ)) = (P.u,0)
        rw [ha,hv]
        norm_num
      dsimp only [row]
      rw [good _ hu,map_zero,smul_zero]
    · have hza : z a = 0 := by
        change (((w.get a).2 % 2 : ℤ):k)/2 = 0
        rw [ha]
        norm_num
      have hc : cardinalAtPhysicalUnit1240 d (v a) (z a) = 0 := by
        rw [hza]; exact generic_cardinal_zero_at_unit1240 d _ hv
      have hw0 : weight v = 0 := Finset.prod_eq_zero (Finset.mem_univ a) hc
      rw [hw0,zero_smul]


private theorem word_move_support_inclusion31 [CharZero k] {V : Type} (g : V→ℤ) (u : Taylor.Co k V)
    (w : List V) (z : V) (hz : z∈((Unsuspend.move g u) w).support) : z∈(u w).support := by
  apply Finsupp.mem_support_iff.mpr
  intro e
  apply Finsupp.mem_support_iff.mp hz
  change (koszulSign k _ • u w) z=0
  rw [Finsupp.smul_apply,e,smul_zero]

private theorem word_move_preserves_norm31 [CharZero k] {V : Type} (g : V→ℤ) (u : Taylor.Co k V)
    (e : V) (h : norm e u) : norm e (Unsuspend.move g u) := by
  intro w he
  change koszulSign k _ • u w=0
  rw [h w he,smul_zero]

private theorem word_move_preserves_fixed31 [CharZero k] (P : Palette k I) (f : Arrays P)
    (hf : Fixed f) : Fixed (Unsuspend.move (wt true P.g) f) := by
  apply (fixed_iff _).mpr
  intro w
  change push id chargeQ (koszulSign k _ • f w) =
      koszulSign k (degree chargeQ w) • (koszulSign k _ • f w)
  rw [map_smul,(fixed_iff _).mp hf w,smul_comm]

/-- The entire original linear interpolation is defined on the *same* tail,
at any degree, width and filtration index, with the actual Cliff involution. -/
theorem originalSignedArityLiftTakesEachEvenTailToFixedTail31 [CharZero k]
    (P : Palette k I) (n : ℕ) (M s p : ℤ) (u : Arrays P) (hu : u∈tail P .even M s p) :
    originalSignedArityLift31 P n u ∈ tail P .fixed M s p := by
  let h := Unsuspend.move (Unsuspend.susp P) u
  let t := originalOddIntegralExtensionL31 P n h
  have hg : HigherReconstruction.Characteristic.ArrayGraded (wt false P.g) p h :=
    Unsuspend.shunt_graded (Unsuspend.susp P) p u (tail_grade P hu)
  have hn : norm (P.u,0) h := word_move_preserves_norm31 _ u _ (tail_norm P hu)
  have hw : Taylor.Filtered P M s false h := fun w z hz =>
    ((tail_iff P).mp hu).2 w z (word_move_support_inclusion31 _ u w z hz)
  have cg := actualLinearPBWLiftPreservesEveryGradingAndEveryConcreteWeight31 P n h
  have tg := cg.1 p hg
  have tw := cg.2 M s hw
  have tn := actualArityLinearOddLiftPreservesHonestStrictUnit31 P n h hn
  change Unsuspend.move (wt true P.g) t ∈ tail P .fixed M s p
  apply (tail_iff P).mpr
  refine ⟨⟨⟨word_move_preserves_norm31 _ t _ tn,Unsuspend.shunt_graded _ _ t tg⟩,
    mem_fixed.mpr (word_move_preserves_fixed31 P t (originalArityLiftAlwaysActuallyFixed31 P n h))⟩,?_⟩
  intro w z hz
  exact tw w z (word_move_support_inclusion31 _ t w z hz)

/-- DR(2.10) on the native new ODD lifted series for ALL simultaneously
weighted arbitrary completed input vectors, not just one pure Taylor row or
one input basis. -/
theorem trueOriginalCompletedOddFullSimultaneousFilteredEstimate31 [CharZero k]
    {P : Palette k I} {W n : ℕ} (T : Series P W) (x : Fin n→Letter k I) (a : Fin n→ℤ)
    (ha : ∀i,1≤a i) (hx : ∀i,(x i).2∈Weight.space k I W ((x i).1+1) (a i)) :
    originalCompletedOddTaylor31 T (List.ofFn x)∈tail P .fixed (W:ℤ) (∑i,a i) ((∑i,(x i).1)+1) :=
  originalSignedArityLiftTakesEachEvenTailToFixedTail31 P _ _ _ _ _
    (Stage.Shift.filtered T x a ha hx)

#print axioms actualArityLinearOddLiftPreservesHonestStrictUnit31
#print axioms originalSignedArityLiftTakesEachEvenTailToFixedTail31
#print axioms trueOriginalCompletedOddFullSimultaneousFilteredEstimate31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
