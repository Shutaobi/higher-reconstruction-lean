import HigherReconstruction.HHPrimitiveLimit

/-!
# §4: compatibility with an actual given retained-stage map

Only the forward initial restriction is imposed. Compatibility of the
full inverse with the chosen stage inverse follows formally, including
the exact stage projections on both sides of the square.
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
  (f : Transition (model M m h) (model N n h))
  (g : Transition (model N n h) (model M m h))

def Restricts (u : Transition M N) : Prop :=
  (expand (down k N.g q)).comp (expand u.f) = (expand f.f).comp (expand (down k M.g q))

def Extends : Prop :=
  ∃ (u : Transition M N) (v : Transition N M), u.f [] = 0 ∧ v.f [] = 0 ∧
    (expand v.f).comp (expand u.f) = LinearMap.id ∧
    (expand u.f).comp (expand v.f) = LinearMap.id ∧ Restricts m n h f u

theorem restricts_iff (u : Transition M N) :
    Restricts m n h f u ↔
      (stage N.g (q-1+1)).comp (expand u.f) = zeroLift N.g (q-1) (padded m n h f).f := by
  rw [padded_expand,sub_add_cancel,← up_down,LinearMap.comp_assoc,restore]
  refine ⟨fun e => congrArg (fun z => (expand (up k N.g q)).comp z) e,fun e => ?_⟩
  exact LinearMap.ext fun x => up_injective N.g q (LinearMap.congr_fun e x)

theorem restricts_inverse (inv : (expand g.f).comp (expand f.f) = LinearMap.id)
    (u : Transition M N) (v : Transition N M) (uv : (expand u.f).comp (expand v.f) = LinearMap.id)
    (keep : Restricts m n h f u) : Restricts n m h g v := by
  unfold Restricts at *
  rw [← LinearMap.id_comp ((expand (down k M.g q)).comp (expand v.f)),← inv,
    LinearMap.comp_assoc,← LinearMap.comp_assoc _ _ (expand f.f),← keep,
    LinearMap.comp_assoc _ _ (expand (down k N.g q)),uv,LinearMap.comp_id]

theorem extends_iff (inv : (expand g.f).comp (expand f.f) = LinearMap.id)
    (inv' : (expand f.f).comp (expand g.f) = LinearMap.id) :
    Extends m n h f ↔ ExtendsPair (Frame.fromStage m n h f g inv inv') := by
  constructor
  · rintro ⟨u,v,zu,zv,vu,uv,keep⟩
    exact ⟨u,v,zu,zv,vu,uv,(restricts_iff m n h f u).mp keep,
      (restricts_iff n m h g v).mp (restricts_inverse m n h f g inv u v uv keep)⟩
  · rintro ⟨u,v,zu,zv,vu,uv,keep,_⟩
    exact ⟨u,v,zu,zv,vu,uv,(restricts_iff m n h f u).mpr keep⟩

#print axioms restricts_iff
#print axioms restricts_inverse
#print axioms extends_iff
end Cut
end HigherReconstruction.HHPrimitive

