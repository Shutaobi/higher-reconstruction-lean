import HigherReconstruction.HHPrimitiveLater
import HigherReconstruction.HHPrimitiveInverse

/-!
# §4: descent of a lifted map to retained source and target models

Projectivity or a chain section is not an input.  Factor the Taylor map
through the source projection by degree, and cancel that projection with
its graded section only *after* proving equality upon precomposition.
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


theorem lower_project (h : B → ℤ) (q : ℤ) (f : Arrays k A B) :
    (stage h (q+1)).comp (expand f) = zeroLift h q f := stage_expand _ _ _

theorem lower_factor {g : A → ℤ} {h : B → ℤ} {c : Arrays k A B}
    (neg : ∀ a, g a ≤ -1) (gc : Graded g h c) (q : ℤ) :
    (zeroLift h q c).comp (stage g (q+1)) = zeroLift h q c :=
  expand_stage_factor _ _ _ (taylor_weight_drop g h _ c neg gc)

namespace Cut

variable (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0) (h : q ≤ -1)

theorem down_coal (M : Model k A R) (m : ∀ a, M.m [a] = 0) :
    Coal M (model M m h) (expand (down k M.g q)) :=
  let t := projection M m h
  Coal.of_array t.grade t.strict t.id0

theorem up_coal (M : Model k A R) (m : ∀ a, M.m [a] = 0) :
    Coal (model M m h) M (expand (up k M.g q)) := by
  apply Coal.of_array (window M m h).gr (window M m h).st
  intro a _
  change M.proj (raw k M.g q (Finsupp.single a 1)) = _
  rw [raw_single,proj_single]

theorem descend_comp (t : Transition M N) (bottom : ∀ b, q ≤ N.g b) :
    (expand (pre M.g q t.f)).comp (expand (down k M.g q)) = expand t.f := by
  rw [expand_pre,LinearMap.comp_assoc,up_down]
  exact taylor_factors M.g N.g q t.f M.nonpos bottom t.grade

def descend (t : Transition M N) (bottom : ∀ b, q ≤ N.g b) :
    Transition (model M m h) N where
  f := pre M.g q t.f
  grade := by
    intro w hw b hb
    change N.g b = degree (grade M.g q) w
    rw [← degree_map]
    exact t.grade _ (fun e => hw (List.map_eq_nil_iff.mp e)) b hb
  strict := by
    constructor
    · exact t.strict.unit
    · intro w hu hn
      exact t.strict.higher _ (List.mem_map.mpr ⟨_,hu,rfl⟩) (by rw [List.length_map]; exact hn)
  id0 a ha := (t.id0 a.val ha).trans (proj_single M m h a).symm
  amap := by
    let T := expand (pre M.g q t.f)
    let π := expand (down k M.g q)
    have agree : (N.b.comp T).comp π = (T.comp (model M m h).b).comp π := by
      have d : T.comp π = expand t.f := descend_comp t bottom
      have chain : (model M m h).b.comp π = π.comp M.b := (projection M m h).amap
      rw [LinearMap.comp_assoc,d,t.amap,LinearMap.comp_assoc,chain,← LinearMap.comp_assoc,d]
    have eq := congrArg (fun x : Words k A →ₗ[k] Words k B => x.comp (expand (up k M.g q))) agree
    change ((N.b.comp T).comp π).comp _ = ((T.comp (model M m h).b).comp π).comp _ at eq
    rw [LinearMap.comp_assoc,LinearMap.comp_assoc _ π _,show π.comp (expand (up k M.g q)) =
      LinearMap.id from down_up _ _,LinearMap.comp_id,LinearMap.comp_id] at eq
    exact eq

variable (l : LowerArrow M N q) (g : LowerArrow N M q)
  (deep : q ≤ -2) (e : l.f [] = 0) (e' : g.f [] = 0)

def liftMap (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0) (h : q ≤ -1)
    (l : LowerArrow M N q) (deep : q ≤ -2) (e : l.f [] = 0) (F : Lift l h) :
    Transition M (model N n h) where
  f := F.val
  grade := F.property.grade
  strict := ⟨F.property.unit,F.property.normalized⟩
  id0 a ha := by
    rw [(data l m n h deep e).zero_unchanged F a ha]
    exact (target l n h).id0 a ha
  amap := F.property.chain

def asStage (deep : q ≤ -2) (e : l.f [] = 0) (F : Lift l h) :
    Transition (model M m h) (model N n h) :=
  descend m h (liftMap m n h l deep e F) (bottom N n h)

theorem pre_lower (F : Lift l h) :
    zeroLift (grade N.g q) q (pre M.g q F.val) =
      ((expand (down k N.g q)).comp (zeroLift N.g q l.f)).comp (expand (up k M.g q)) := by
  rw [lift_pre,← lower_project,F.property.lower,lift_push]

theorem pre_retract (inv : l.Retracts g) (F : Lift l h) (G : Lift g h) :
    (zeroLift (grade M.g q) q (pre N.g q G.val)).comp
      (zeroLift (grade N.g q) q (pre M.g q F.val)) = stage (grade M.g q) (q+1) := by
  rw [pre_lower h g G,pre_lower h l F,LinearMap.comp_assoc,
    ← LinearMap.comp_assoc _ _ (expand (up k N.g q)),
    ← LinearMap.comp_assoc _ _ (expand (up k N.g q)),up_down,
    LinearMap.comp_assoc _ _ (expand (down k M.g q)),← LinearMap.comp_assoc _ _ (zeroLift M.g q g.f),
    ← LinearMap.comp_assoc (zeroLift N.g q l.f) (stage N.g q) (zeroLift M.g q g.f),
    zeroLift_factors N.g M.g q g.f N.nonpos g.gr,
    show (zeroLift M.g q g.f).comp (zeroLift N.g q l.f) = stage M.g (q+1) from inv,
    ← up_stage,← LinearMap.comp_assoc,down_up,LinearMap.id_comp]

#print axioms descend
#print axioms asStage
#print axioms pre_retract
end Cut
end HigherReconstruction.HHPrimitive

