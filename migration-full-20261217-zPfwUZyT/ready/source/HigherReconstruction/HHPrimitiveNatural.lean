import HigherReconstruction.HHPrimitiveConnect
import HigherReconstruction.HHPrimitiveLowerPull

/-!
# §4: naturality on the connecting map

The actual lower pullback is that of f (not a nominal bijection on
cohomology). On a lower cochain, the lift F gives exactly this pullback.
On degree d the difference η(y∘F₁) − F*η(y) is lower. Its coboundary
is precisely the difference of the two proposed representatives.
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


theorem evOne_pull {f : Arrays k A B} (gr : Graded M.g N.g f) (st : Strict M.u N.u f)
    (z : cochains k X N.g N.u (-q)) :
    evOne (pull gr st (-q) z) = (evOne z).comp (topUnary q gr) := by
  apply LinearMap.ext
  intro x
  change z.val (expand f (letter (out k M.g q x))) =
    z.val (letter (out k N.g q (topUnary q gr x)))
  rw [expand_letter,top_unary_apply]

namespace StageData
variable {f : Arrays k A B} (s : StageData M N.g q N.m f N.u)
  (id0 : M.UnaryOnH0 N f) (F : StrictLifts M.g N.g q M.u M.m N.m f N.u)

def arrow : LowerArrow M N q := ⟨f,s.gf,s.strict,id0,s.compat⟩

def lifted : Transition M N where
  f := F.val
  grade := F.property.grade
  strict := ⟨F.property.unit,F.property.normalized⟩
  id0 a ha := by rw [s.zero_unchanged F a ha,id0 a ha]
  amap := F.property.chain

theorem pull_agrees (z : cochains k X N.g N.u p) (hz : Below N q z) :
    pull (s.lifted id0 F).grade (s.lifted id0 F).strict p z =
      pull s.gf s.strict p z := by
  apply Subtype.ext
  change z.val.comp (expand F.val) = (pull (s.arrow id0).gr (s.arrow id0).st p z).val
  rw [(s.arrow id0).projected z hz]
  unfold Below at hz
  conv => lhs; rw [← hz,LinearMap.comp_assoc,F.property.lower]
  rfl

variable [Module (Env k R) (Top k M.g q)] [IsScalarTower k (Env k R) (Top k M.g q)]
  [Module (Env k R) (Top k N.g q)] [IsScalarTower k (Env k R) (Top k N.g q)]
  [Module (Env k R) X] [IsScalarTower k (Env k R) X]
  (a₁ : SourceActions M q) (a₂ : PulledActions (h := N.g) (q := q) M N.m f)
  (aN : SourceActions N q)

include id0 in
theorem boundary_witness (y : Top k N.g q →ₗ[Env k R] X) :
    ∃ v : cochains k X M.g M.u (-q), Below M q v ∧
    d M (actions k R X) (-q) v =
      (connectingCycle a₁ s.minimal s.deep (y.comp (s.layerMap a₁ a₂ F))).val.val -
      pull s.gf s.strict (-q+1) (connectingCycle aN s.unit'.unary_zero s.deep y).val.val := by
  let t := s.lifted id0 F
  let H := s.layerMap a₁ a₂ F
  let D := actions k R X
  let z := extension s.deep y
  let w := extension s.deep (y.comp H)
  have hz : evOne z = y.restrictScalars k := eta_ev s.deep _
  have hw : evOne w = (y.comp H).restrictScalars k := eta_ev s.deep _
  refine ⟨w - pull t.grade t.strict (-q) z, ?_, ?_⟩
  · rw [below_critical,evOne_sub,sub_eq_zero,evOne_pull t.grade t.strict,hw,hz]
    exact LinearMap.ext fun _ => rfl
  · have lowz : Below N q (d N D (-q) z) :=
      (connectingCycle aN s.unit'.unary_zero s.deep y).val.property
    rw [map_sub,d_pull M _ N t.grade t.strict t.id0 t.amap]
    exact congrArg (fun b => d M D (-q) w - b) (s.pull_agrees id0 F _ lowz)

theorem natural (y : Top k N.g q →ₗ[Env k R] X) :
    connect a₁ s.minimal s.deep (y.comp (s.layerMap a₁ a₂ F)) =
      ((s.arrow id0).onLow s.minimal s.unit'.unary_zero s.deep (actions k R X)).onH (-q)
        (connect aN s.unit'.unary_zero s.deep y) := by
  let D := actions k R X
  let z := connectingCycle a₁ s.minimal s.deep (y.comp (s.layerMap a₁ a₂ F))
  let w := connectingCycle aN s.unit'.unary_zero s.deep y
  let i := (s.arrow id0).onLow s.minimal s.unit'.unary_zero s.deep D
  let π := (LinearMap.range ((lower M D s.minimal s.deep).boundary (-q))).mkQ
  obtain ⟨v,hv,e⟩ := s.boundary_witness id0 F a₁ a₂ aN y
  change π z = π (i.cycles (-q) w)
  rw [← sub_eq_zero,← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨⟨v,hv⟩,Subtype.ext (Subtype.ext e)⟩

#print axioms evOne_pull
#print axioms pull_agrees
#print axioms boundary_witness
#print axioms natural
end StageData
end HigherReconstruction.HHPrimitive

