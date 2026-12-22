import HigherReconstruction.HHPrimitiveWindowActions
import HigherReconstruction.HHPrimitiveArray

/-!
# §4: maps on a lower stage through a reindexed upper stage

The two lower arrays are the only input maps. Projection of the first
and restriction of the reverse supply the exact StageData and LowerArrow
required for the correction theorem. The lower inverse identities are
preserved because the intervening projection deletes nothing at q+1.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k R A B X : Type u} [Field k] [Ring R] [Algebra k R] [AddCommGroup X] [Module k X]
  {q p : ℤ} {M : Model k A R} {N : Model k B R} {D : Actions k R X}

namespace LowerArrow
variable (l : LowerArrow M N q)

theorem bar :
    (barOnStage N.g (q+1) N.m).comp (zeroLift N.g q l.f) =
    (zeroLift N.g q l.f).comp (barOnStage M.g (q+1) M.m) := by
  have fact : (zeroLift N.g q l.f).comp (stage M.g (q+1)) = zeroLift N.g q l.f :=
    expand_stage_factor _ _ _ (taylor_weight_drop M.g N.g _ _ M.nonpos l.gr)
  apply ext_word
  intro w
  simp only [LinearMap.comp_apply]
  by_cases hw : Retained M.g (q+1) w
  · exact l.compat w hw
  · have fz := LinearMap.congr_fun fact (word w)
    have bz := LinearMap.congr_fun (barOnStage_restricts M.g (q+1) M.m) (word w)
    simp only [LinearMap.comp_apply,stage_word_drop _ _ _ hw,map_zero] at fz bz
    rw [← fz,← bz,map_zero,map_zero]

end LowerArrow

namespace Cut

variable (l : LowerArrow M N q) (g : LowerArrow N M q)
  (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0) (h : q ≤ -1)

def target : LowerArrow M (model N n h) q where
  f := push N.g q l.f
  gr := by
    intro w hw b hb
    have nz := Finsupp.mem_support_iff.mp hb
    rw [push,clip_eval] at nz
    exact l.gr w hw b.val (Finsupp.mem_support_iff.mpr nz)
  st := by
    constructor
    · rw [push,l.st.unit]
      exact clip_single N.g q N.u (unit N h).property 1
    · intro w hu hn
      rw [push,l.st.higher w hu hn,map_zero]
  id0 a ha := (proj_clip N h (l.f [a])).trans (l.id0 a ha)
  compat := by
    have eq : (barOnStage (grade N.g q) (q+1) (ops N q)).comp
        (zeroLift (grade N.g q) q (push N.g q l.f)) =
        (zeroLift (grade N.g q) q (push N.g q l.f)).comp (barOnStage M.g (q+1) M.m) := by
      rw [lift_push,← LinearMap.comp_assoc,down_bar N n _,LinearMap.comp_assoc,l.bar,
        LinearMap.comp_assoc]
    exact fun w _ => LinearMap.congr_fun eq (word w)

def domain : LowerArrow (model M m h) N q where
  f := pre M.g q l.f
  gr := by
    intro w hw b hb
    change N.g b = degree (grade M.g q) w
    rw [← degree_map]
    exact l.gr _ (fun e => hw (List.map_eq_nil_iff.mp e)) b hb
  st := by
    constructor
    · exact l.st.unit
    · intro w hu hn
      exact l.st.higher _ (List.mem_map.mpr ⟨_,hu,rfl⟩) (by rw [List.length_map]; exact hn)
  id0 a ha := (l.id0 a.val ha).trans (proj_single M m h a).symm
  compat := by
    have eq : (barOnStage N.g (q+1) N.m).comp (zeroLift N.g q (pre M.g q l.f)) =
        (zeroLift N.g q (pre M.g q l.f)).comp (barOnStage (grade M.g q) (q+1) (ops M q)) := by
      rw [lift_pre,← LinearMap.comp_assoc,l.bar,LinearMap.comp_assoc,
        LinearMap.comp_assoc,up_bar M m _ (by omega)]
    exact fun w _ => LinearMap.congr_fun eq (word w)

theorem target_domain (inv : l.Retracts g) :
    (target l n h).Retracts (domain g n h) := by
  change (zeroLift M.g q (pre N.g q g.f)).comp
    (zeroLift (grade N.g q) q (push N.g q l.f)) = stage M.g (q+1)
  rw [lift_pre,lift_push,LinearMap.comp_assoc,← LinearMap.comp_assoc _ _ (expand (up k N.g q)),
    up_down,← LinearMap.comp_assoc,zeroLift_factors N.g M.g q g.f N.nonpos g.gr]
  exact inv

theorem domain_target (inv : g.Retracts l) :
    (domain g n h).Retracts (target l n h) := by
  change (zeroLift (grade N.g q) q (push N.g q l.f)).comp
    (zeroLift M.g q (pre N.g q g.f)) = stage (grade N.g q) (q+1)
  rw [lift_pre,lift_push,LinearMap.comp_assoc,← LinearMap.comp_assoc _ _ (zeroLift N.g q l.f),
    show (zeroLift N.g q l.f).comp (zeroLift M.g q g.f) = stage N.g (q+1) from inv,
    ← up_stage,← LinearMap.comp_assoc,down_up,LinearMap.id_comp]

def data (deep : q ≤ -2) (empty : l.f [] = 0) :
    StageData M (model N n h).g q (model N n h).m (target l n h).f (model N n h).u where
  deep := deep
  nonpos' := (model N n h).nonpos
  bottom := bottom N n h
  minimal := m
  unit' := ⟨(model N n h).unitGrade,minimal N n h,(model N n h).unitLeft,
    (model N n h).unitRight,(model N n h).unitHigher⟩
  grade' := (model N n h).grade
  square' := (model N n h).square
  gf := (target l n h).gr
  empty := by change clip k N.g q (l.f []) = 0; rw [empty,map_zero]
  strict := (target l n h).st
  compat := (target l n h).compat

#print axioms LowerArrow.bar
#print axioms target
#print axioms domain
#print axioms target_domain
#print axioms domain_target
#print axioms data
end Cut
end HigherReconstruction.HHPrimitive

