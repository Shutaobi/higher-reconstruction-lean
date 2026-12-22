import HigherReconstruction.HHBarCharPolynomial
import HigherReconstruction.HHBarCharTaylor

/-!
# §2.4: comparison by relative restriction and all finite jets

The relative cohomology groups are kept distinct. In particular there
is NO assumption that HH over k[t] is the polynomial module on absolute
HH. Only evaluation takes values in a module of polynomials. The inputs
to the final theorem are the two Morita restriction facts, compatibility
of restriction and evaluation with reduction, the signed Lowen formula
on finite jets, and the ordinary Gerstenhaber product identities.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k] {g : A → ℤ} {p q r : ℤ}


namespace AlgebraBar
open Omitted
attribute [local instance] allAdd allGroup allModule
set_option maxHeartbeats 550000
universe u v u' v'
variable (B : AlgebraBar k g)

/-- At a fixed cohomological degree, Obj₀ is the relative cohomology
of object zero, Pair of the two-object category, and their subscript-N
versions are over k[t]/t^N. The maps below are only used as functions. -/
structure RelativeHH (p : ℤ) where
  Obj₀ : Type u
  Pair : Type v
  Obj₀N : ℕ → Type u'
  PairN : ℕ → Type v'
  extend : B.HH p → Obj₀
  restrict : Pair → Obj₀
  evaluate : Pair → (ℕ →₀ B.H p)
  reduce₀ : ∀ N, Obj₀ → Obj₀N N
  reduce : ∀ N, Pair → PairN N
  restrictN : ∀ N, PairN N → Obj₀N N
  oneJet : ∀ N, PairN N → Fin N → B.HH p
  res_natural : ∀ N a, restrictN N (reduce N a) = reduce₀ N (restrict a)
  eval_natural : ∀ N a (i : Fin N),
    Polynomial.jet N (evaluate a) i = B.chi p (oneJet N (reduce N a) i)

namespace RelativeHH

variable {B} (R : B.RelativeHH p)

structure Morita : Prop where
  full : Function.Bijective R.restrict
  jets : ∀ N, 0 < N → Function.Injective (R.restrictN N)

/-- Lowen at every *finite* order, as a wordwise formula on object one.
No factorial, commutator, exponential or evaluated polynomial in the input. -/
def Lowen (x : Letters k A) : Prop :=
  ∀ (z : B.cycles p) (N : ℕ), 0 < N →
    ∃ a : R.PairN N, R.restrictN N a = R.reduce₀ N (R.extend (B.cls p z)) ∧
      ∀ i : Fin N, ∃ c : B.cycles p, B.cls p c = R.oneJet N a i ∧
        ∀ v : List A, read c.val v = corestrict (z.val (gaps (-x) i.val v))

def lift (M : R.Morita) (z : B.HH p) : R.Pair := (M.full.surjective (R.extend z)).choose

theorem lift_restrict (M : R.Morita) (z : B.HH p) :
    R.restrict (R.lift M z) = R.extend z := (M.full.surjective (R.extend z)).choose_spec

theorem lift_unique (M : R.Morita) (z : B.HH p) {a : R.Pair} (ha : R.restrict a = R.extend z) :
    a = R.lift M z := M.full.injective (ha.trans (R.lift_restrict M z).symm)

variable [CharZero k] {x : Letters k A} {w : B.cycles 0}

theorem all_jets (M : R.Morita) (L : R.Lowen x) (hw : w.val = put g 0 x)
    (z : B.HH p) (N : ℕ) (i : Fin N) :
    R.oneJet N (R.reduce N (R.lift M z)) i =
      (i.val.factorial : k)⁻¹ • (⇑(B.ad w p))^[i.val] z := by
  obtain ⟨d,rfl⟩ := B.cls_surjective p z
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
  obtain ⟨a,ha,f⟩ := L d N hN
  have e : R.reduce N (R.lift M (B.cls p d)) = a := by
    apply M.jets N hN
    rw [R.res_natural,R.lift_restrict,ha]
  obtain ⟨c,hc,h⟩ := f i
  have eq : c = B.divided w d i.val := by
    have fc : Form g p c.val := c.property.1
    have fy : Form g p (B.divided w d i.val).val := (B.divided w d i.val).property.1
    have t : read c.val = read (B.divided w d i.val).val :=
      funext fun v => (h v).trans (B.divided_all hw d i.val v).symm
    apply Subtype.ext
    exact fc.read_pack.symm.trans ((congrArg (Characteristic.pack g p) t).trans fy.read_pack)
  rw [e,← hc,eq,divided_mk]

theorem polynomial (M : R.Morita) (L : R.Lowen x) (hw : w.val = put g 0 x)
    {r : ℕ} (h : B.Expires r w) (z : B.HH p) :
    R.evaluate (R.lift M z) = B.exponential h z := by
  apply Polynomial.separated
  intro N
  funext i
  rw [R.eval_natural,R.all_jets M L hw]
  rfl

/-- The comparison is an equality at every scalar, with sign +1 in
the convention where the actual suspended insertion is −sW. -/
theorem twist {I : Type*} [Fintype I] {μ : B.Total →ₗ[k] B.Total →ₗ[k] B.Total}
    (M : R.Morita) (L : R.Lowen x) (hw : w.val = put g 0 x)
    (G : Gerstenhaber μ B.lie B.parity)
    (e : I → B.cycles 0) (he : ∀ i, B.Strict (e i)) (cubic : B.Cubic μ e w)
    (z : B.HH p) (t : k) :
    Polynomial.value t (R.evaluate (R.lift M z)) = B.chi p (B.expAt (Fintype.card I) w z t) := by
  have h := B.expires G e he w ⟨x,hw⟩ cubic
  rw [R.polynomial M L hw h,B.specialize]

#print axioms all_jets
#print axioms polynomial
#print axioms twist
end RelativeHH
end AlgebraBar
end HigherReconstruction.Characteristic
