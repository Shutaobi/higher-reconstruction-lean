import HigherReconstruction.HHPrimitiveLiftIso

/-!
# §4: passage from reindexed models back to full padded lower arrows

Inserting new layers must preserve both the chosen forward truncation and
its given inverse. The latter follows by composing with the two inverse
identities, not from a hypothesis on a separately supplied inverse lift.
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


namespace Cut
variable (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0) (h : q ≤ -1)
  (t : Transition (model M m h) (model N n h))

theorem all_stage (g : A → ℤ) (bot : ∀ a, q ≤ g a) :
    stage (k := k) g q = LinearMap.id := by
  apply ext_word
  intro w
  exact stage_word_keep _ _ _ (fun a _ => bot a)

theorem bar_here (M : Model k A R) (m : ∀ a, M.m [a] = 0) :
    barOnStage (grade M.g q) q (ops M q) = (model M m h).b := by
  rw [barOnStage,← stage_insertion (grade M.g q) q (ops M q) (fun a => M.nonpos a.val) (ops_min M m) (ops_grade M),
    all_stage (grade M.g q) (fun a => a.property),LinearMap.id_comp]
  rfl

def restore : Words k A →ₗ[k] Words k B :=
  (expand (up k N.g q)).comp ((expand t.f).comp (expand (down k M.g q)))

theorem restore_coal : Coal M N (restore m n h t) :=
  (up_coal h N n).comp ((Coal.of_array t.grade t.strict t.id0).comp (down_coal h M m))

theorem restore_bar :
    (barOnStage N.g q N.m).comp (restore m n h t) =
      (restore m n h t).comp (barOnStage M.g q M.m) := by
  rw [restore,← LinearMap.comp_assoc,← up_bar N n q le_rfl,bar_here h N n,
    LinearMap.comp_assoc,← LinearMap.comp_assoc _ _ (model N n h).b,t.amap,
    LinearMap.comp_assoc,← bar_here h M m,down_bar M m,LinearMap.comp_assoc,LinearMap.comp_assoc]

theorem restore_expand :
    zeroLift N.g (q-1) (extract (restore m n h t)) = restore m n h t := by
  rw [← lower_project,sub_add_cancel,(restore_coal m n h t).expand_eq,restore,
    ← LinearMap.comp_assoc,← up_stage,all_stage _ (fun a => a.property),LinearMap.comp_id]

def padded : LowerArrow M N (q-1) where
  f := extract (restore m n h t)
  gr := (restore_coal m n h t).grade
  st := (restore_coal m n h t).strict
  id0 := (restore_coal m n h t).id0
  compat w _ := by
    rw [sub_add_cancel,restore_expand]
    exact LinearMap.congr_fun (restore_bar m n h t) (word w)

theorem padded_empty : (padded m n h t).f [] = 0 :=
  extract_empty (restore_coal m n h t).one

theorem padded_expand : zeroLift N.g (q-1) (padded m n h t).f = restore m n h t :=
  restore_expand m n h t

theorem padded_retract (s : Transition (model N n h) (model M m h))
    (inverse : (expand s.f).comp (expand t.f) = LinearMap.id) :
    (padded m n h t).Retracts (padded n m h s) := by
  unfold LowerArrow.Retracts
  rw [padded_expand,padded_expand,sub_add_cancel,restore,restore,
    LinearMap.comp_assoc,LinearMap.comp_assoc,← LinearMap.comp_assoc _ _ (expand (down k N.g q)),
    down_up,LinearMap.id_comp,← LinearMap.comp_assoc _ _ (expand s.f),
    inverse,LinearMap.id_comp,up_down]

theorem padded_lower (l : LowerArrow M N q) (deep : q ≤ -2) (e : l.f [] = 0)
    (F : Lift l h) :
    (stage N.g (q+1)).comp (zeroLift N.g (q-1) (padded m n h (asStage m n h l deep e F)).f) =
      zeroLift N.g q l.f := by
  have gate : (expand (asStage m n h l deep e F).f).comp (expand (down k M.g q)) =
      expand F.val := descend_comp (liftMap m n h l deep e F) (bottom N n h)
  rw [padded_expand,restore,gate,← LinearMap.comp_assoc,← up_stage,
    LinearMap.comp_assoc,F.property.lower,restore_lower]

end Cut

theorem reverse_compat (l : LowerArrow M N q) (r : LowerArrow N M q)
    (f : LowerArrow M N (q-1)) (g : LowerArrow N M (q-1))
    (inv : l.Retracts r) (rev : g.Retracts f)
    (agree : (stage N.g (q+1)).comp (zeroLift N.g (q-1) f.f) = zeroLift N.g q l.f) :
    (stage M.g (q+1)).comp (zeroLift M.g (q-1) g.f) = zeroLift M.g q r.f := by
  unfold LowerArrow.Retracts at inv rev
  rw [sub_add_cancel] at rev
  rw [← inv,LinearMap.comp_assoc,← agree,LinearMap.comp_assoc,rev,
    (stages_comp N.g q (q+1) (by omega)).1,lower_factor N.nonpos r.gr]

#print axioms Cut.padded
#print axioms Cut.padded_retract
#print axioms Cut.padded_lower
#print axioms reverse_compat
end HigherReconstruction.HHPrimitive

