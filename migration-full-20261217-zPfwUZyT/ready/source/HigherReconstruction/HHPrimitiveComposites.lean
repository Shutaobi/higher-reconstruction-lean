import HigherReconstruction.HHPrimitiveHigh
import HigherReconstruction.HHPrimitiveRoundtrip
import HigherReconstruction.HHPrimitiveWindowTop

/-!
# §4: the two actual unary composites in high stages

The round-trip cocycle, not a chosen preimage modulo the image of
evaluation, is tested with y=id. Its vanishing on singleton words
therefore proves the actual equality G₁ F₁ = id. The argument only
uses the high Ext bound on the source side of this identity.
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

namespace StageData
variable {C H : Type u} {E : Model k C R} {T : Model k H R}
  (w : Window M T q) (v : Window E N q)
  {f : Arrays k A B} (s : StageData M N.g q N.m f N.u)
  (id0 : M.UnaryOnH0 N f) (F : StrictLifts M.g N.g q M.u M.m N.m f N.u)
  {u : Arrays k C H} (r : StageData E T.g q T.m u T.u)
  (id0' : E.UnaryOnH0 T u) (G : StrictLifts E.g T.g q E.u E.m T.m u T.u)
  (inv : LowerRetract w v (s.arrow id0) (r.arrow id0'))

def along (z : cochains k X M.g M.u p) : cochains k X M.g M.u p :=
  pull (s.lifted id0 F).grade (s.lifted id0 F).strict p
    (pull v.gr v.st p (pull (r.lifted id0' G).grade (r.lifted id0' G).strict p
      (pull w.gr w.st p z)))

include inv in
theorem round_closed (z : cochains k X M.g M.u (-q))
    (hz : Below M q (d M D (-q) z)) :
    d M D (-q) (z - along w v s id0 F r id0' G z) = 0 := by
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
  change d M D (-q) (z - pull a.grade a.strict (-q) b) = 0
  rw [map_sub,d_pull M D N a.grade a.strict a.id0 a.amap,db,de,dt,sub_eq_zero]
  exact (pull_back_low w v s id0 F r id0' G inv _ hz).symm


def fullUnary (v : Window E N q) (F : StrictLifts M.g N.g q M.u M.m N.m f N.u) :
    Top k M.g q →ₗ[k] Top k E.g q :=
  (topUnary q v.gr).comp (topUnary q F.property.grade)

theorem ev_along (z : cochains k X M.g M.u (-q)) :
    evOne (along w v s id0 F r id0' G z) =
      (evOne z).comp ((fullUnary w G).comp (fullUnary v F)) := by
  rw [along,evOne_pull (s.lifted id0 F).grade (s.lifted id0 F).strict,
    evOne_pull v.gr v.st, evOne_pull (r.lifted id0' G).grade (r.lifted id0' G).strict,
    evOne_pull w.gr w.st]
  rfl

variable [Module (Env k R) (Top k M.g q)] [IsScalarTower k (Env k R) (Top k M.g q)]
  (aM : SourceActions M q)
  {Q J Z : Type u} [Ring Q] [Algebra k Q]
  {U : Model k J R} {P : DGSide U Q} (L : Resolutions P)
  (t : Transition M U) (qi : Function.Bijective (Unary.onH (M.d₁_unary U t.amap)))
  [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] (I : Ideal Z)
  [IsAdicComplete I Z] (hI : I ≤ Ideal.jacobson ⊥)
  (residue : Function.Surjective (algebraMap k (Z ⧸ I)))
  (finite : letI := leftModule k R (Top k M.g q); Module.Finite R (Top k M.g q))
  (eig : EigenInput k) (cutoff : ℤ) (bound : ∀ i j, cutoff < j → Subsingleton (pairExt L i j))

include inv aM qi hI residue finite eig bound in
theorem composite_id (high : cutoff < -q) :
    Function.LeftInverse (fullUnary w G) (fullUnary v F) := by
  let y : Top k M.g q →ₗ[Env k R] Top k M.g q := LinearMap.id
  let z := extension s.deep y
  let D := actions k R (Top k M.g q)
  have low : Below M q (d M D (-q) z) :=
    below_d_of_bimodule aM s.minimal s.deep z y (eta_ev s.deep _).symm
  have closed := round_closed w v s id0 F r id0' G inv z low
  have zero := unary_above L t qi I hI residue finite eig cutoff bound
    s.minimal s.minimal_d₁ s.deep high _ closed
  rw [evOne_sub,ev_along w v s id0 F r id0' G,
    show evOne z = y.restrictScalars k from eta_ev s.deep _] at zero
  intro x
  have e : x - fullUnary w G (fullUnary v F x) = 0 := LinearMap.congr_fun zero x
  exact (sub_eq_zero.mp e).symm

#print axioms round_closed
#print axioms ev_along
#print axioms composite_id
end StageData
end HigherReconstruction.HHPrimitive

