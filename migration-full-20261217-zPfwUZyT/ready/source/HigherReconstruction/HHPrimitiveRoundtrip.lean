import HigherReconstruction.HHPrimitiveNatural
import HigherReconstruction.HHPrimitiveProjection

/-!
# §4: a shorter corollary via mutual lifts, part I

A cochain in degree d whose coboundary is lower descends through
the graded section of the projection although the section need not
be a chain map. All inverse identities in this file are at P_{d−2}.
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

variable {C H : Type u} {E : Model k C R} {T : Model k H R}
  (w : Window M T q) (v : Window E N q) (l : LowerArrow M N q) (g : LowerArrow E T q)

theorem below_relax (z : cochains k X M.g M.u p) (h : Below M q z) :
    Below M (q-1) z := by
  apply (below_iff _).mpr
  intro l hl
  exact (below_iff _).mp h l fun keep => hl fun a ha => by
    have := keep a ha
    omega

theorem Window.recover_low (z : cochains k X M.g M.u p) (hz : Below M q z) :
    pull w.proj.grade w.proj.strict p (pull w.gr w.st p z) = z := by
  apply Subtype.ext
  change (z.val.comp (expand w.j)).comp (expand w.proj.f) = z.val
  rw [LinearMap.comp_assoc,w.jp]
  have weak := below_relax z hz
  unfold Below at weak
  rwa [sub_add_cancel] at weak

theorem Window.section_chain (z : cochains k X M.g M.u (-q))
    (hz : Below M q (d M D (-q) z)) :
    d T D (-q) (pull w.gr w.st (-q) z) = pull w.gr w.st (-q+1) (d M D (-q) z) :=
  w.descend D z _ le_rfl (w.recover_low _ hz).symm

/-- Only the once-truncated arrays occur, and both sides are further
projected to P_{d−2}. In particular the equation contains no lift
variable, no inverse in degree q and no equality on cohomology. -/
def LowerRetract : Prop :=
  (stage M.g (q+1)).comp ((expand w.j).comp
    ((zeroLift T.g q g.f).comp ((expand v.j).comp (zeroLift N.g q l.f)))) =
      stage M.g (q+1)

theorem pull_retract (inv : LowerRetract w v l g)
    (z : cochains k X M.g M.u p) (hz : Below M q z) :
    pull l.gr l.st p (pull v.gr v.st p
      (pull g.gr g.st p (pull w.gr w.st p z))) = z := by
  have ht := below_pull w.gr w.st z hz
  have hn := below_pull v.gr v.st _ (below_pull g.gr g.st _ ht)
  apply Subtype.ext
  rw [l.projected _ hn]
  change ((pull g.gr g.st p (pull w.gr w.st p z)).val.comp
    (expand v.j)).comp (zeroLift N.g q l.f) = z.val
  rw [g.projected _ ht]
  change (((z.val.comp (expand w.j)).comp (zeroLift T.g q g.f)).comp
    (expand v.j)).comp (zeroLift N.g q l.f) = z.val
  simp only [LinearMap.comp_assoc]
  unfold Below at hz
  conv => lhs; rw [← hz,LinearMap.comp_assoc,inv]
  exact hz

namespace StageData
variable {f : Arrays k A B} (s : StageData M N.g q N.m f N.u)
  (id0 : M.UnaryOnH0 N f) (F : StrictLifts M.g N.g q M.u M.m N.m f N.u)
  {u : Arrays k C H} (r : StageData E T.g q T.m u T.u)
  (id0' : E.UnaryOnH0 T u) (G : StrictLifts E.g T.g q E.u E.m T.m u T.u)

theorem pull_back_low (inv : LowerRetract w v (s.arrow id0) (r.arrow id0'))
    (z : cochains k X M.g M.u p) (hz : Below M q z) :
    pull (s.lifted id0 F).grade (s.lifted id0 F).strict p
      (pull v.gr v.st p (pull (r.lifted id0' G).grade (r.lifted id0' G).strict p
        (pull w.gr w.st p z))) = z := by
  have ht := below_pull w.gr w.st z hz
  rw [r.pull_agrees id0' G _ ht,s.pull_agrees id0 F _
    (below_pull v.gr v.st _ (below_pull r.gf r.strict _ ht))]
  exact pull_retract w v _ _ inv z hz

/- The only use of the two actual lifts is functoriality of δ and
agreement with their prescribed lower arrays. -/
include F G in
theorem roundtrip (inv : LowerRetract w v (s.arrow id0) (r.arrow id0'))
    (z : cochains k X M.g M.u (-q)) (hz : Below M q (d M D (-q) z)) :
    ∃ b : cochains k X N.g N.u (-q), Below N q (d N D (-q) b) ∧
      d M D (-q) (z - pull (s.lifted id0 F).grade (s.lifted id0 F).strict (-q) b) = 0 := by
  let a := s.lifted id0 F
  let c := r.lifted id0' G
  let t := pull w.gr w.st (-q) z
  let e := pull c.grade c.strict (-q) t
  let b := pull v.gr v.st (-q) e
  have dt : d T D (-q) t = pull w.gr w.st (-q+1) (d M D (-q) z) :=
    w.section_chain z hz
  have de : d E D (-q) e = pull c.grade c.strict (-q+1) (d T D (-q) t) :=
    d_pull E D T c.grade c.strict c.id0 c.amap _ t
  have he : Below E q (d E D (-q) e) := by
    rw [de,dt]
    exact below_pull c.grade c.strict _ (below_pull w.gr w.st _ hz)
  have db : d N D (-q) b = pull v.gr v.st (-q+1) (d E D (-q) e) := v.section_chain e he
  refine ⟨b, ?_, ?_⟩
  · rw [db]
    exact below_pull v.gr v.st _ he
  · rw [map_sub,d_pull M D N a.grade a.strict a.id0 a.amap,db,de,dt,sub_eq_zero]
    exact (pull_back_low w v s id0 F r id0' G inv _ hz).symm

#print axioms Window.section_chain
#print axioms pull_retract
#print axioms pull_back_low
#print axioms roundtrip
end StageData
end HigherReconstruction.HHPrimitive

