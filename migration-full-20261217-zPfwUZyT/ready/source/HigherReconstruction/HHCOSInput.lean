import HigherReconstruction.HHRebaseThree
import HigherReconstruction.HHBarStrictDG

/-!
# Universal unital dg algebra of a minimal A∞ algebra: precise external input

This file fixes the typed one-object specialization of Canonaco, Ornaghi,
Stellari, arXiv:2404.06610v3, Remark 3.3 and Proposition 3.5. Use the
adjunction with *strictly unital* morphisms, not merely unital morphisms.
No split-unit hypothesis is needed for the quasi-isomorphism assertion.

The auxiliary dg algebra need not be nonpositive. Its cohomology and every
map on it use the literal weight-wise cycle / boundary quotients. The
adjunction below involves no particular pair of target dg algebras and
makes no assertion that an adjoint map is a quasi-isomorphism.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open scoped TensorProduct
open DGSide Rebase

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q] (φ : R ≃ₐ[k] S)
  {M : Model k A R} {N : Model k B S} {U : Model k J S}


structure Laws (W : ℤ → Submodule k Q) (d : Q →ₗ[k] Q) : Prop where
  grading : DirectSum.IsInternal W
  unit : (1:Q) ∈ W 0
  product : ∀ {i j : ℤ} {x y : Q}, x ∈ W i → y ∈ W j → x*y ∈ W (i+j)
  shift : ∀ {i : ℤ} {x : Q}, x ∈ W i → d x ∈ W (i+1)
  square : ∀ x, d (d x) = 0
  leibniz : ∀ {i : ℤ} {x : Q}, x ∈ W i → ∀ y, d (x*y) =
    d x * y + koszulSign k i • (x * d y)

theorem laws (P : DGSide U Q) : Laws P.weight P.dQ where
  grading := P.internal
  unit := P.one_weight
  product x y := P.mul_grade x y
  shift x := P.dQ_grade x
  square := P.dQ_sq
  leibniz x := P.dQ_leibniz x

/-- Suspended source, unsuspended target. This is the twisting equation
for a strictly unital A∞-morphism into a unital dg algebra. -/
structure Taylor (M : Model k A R) (W : ℤ → Submodule k Q) (d : Q →ₗ[k] Q)
    (p : Words k A →ₗ[k] Q) : Prop where
  empty : p (word []) = 0
  grade : ∀ w, p (word w) ∈ W (degree M.g w+1)
  unit : p (word [M.u]) = 1
  strict : ∀ w, M.u ∈ w → 2 ≤ w.length → p (word w) = 0
  chain : p.comp M.b = -(d.comp p) + quadratic M.g p

theorem taylor (P : DGSide U Q) (s : Transition N U) :
    Taylor N P.weight P.dQ (P.taylorQ s) where
  empty := by rw [taylorQ_eq,LinearMap.comp_apply,taylor_word];simp
  grade w := by
    by_cases hw : w = []
    · rw [hw,taylorQ_eq,LinearMap.comp_apply,taylor_word]
      simp
    rw [P.taylorQ_word s w hw]
    exact P.weight_vec _ _ fun b hb => congrArg (· + 1) (s.grade w hw b hb)
  unit := by rw [P.taylorQ_word s _ (by simp),s.strict.unit,P.one]
  strict w h l := by
    have hw : w ≠ [] := by rintro rfl; simp at h
    rw [P.taylorQ_word s w hw,s.strict.higher w h l,map_zero]
  chain := P.taylorQ_equation s

variable {W : ℤ → Submodule k Q} {d : Q →ₗ[k] Q} {p : Words k A →ₗ[k] Q}
  (h : Taylor M W d p) (m : ∀ a, M.m [a] = 0)

include h m in
theorem unary_cycle (a : A) : d (p (word [a])) = 0 := by
  have H := LinearMap.congr_fun h.chain (word [a])
  have e : M.b (word [a]) = 0 := by
    have f := insertion_letter M.g m (Finsupp.single a 1)
    rw [letter_single,one_smul] at f
    exact f
  rw [LinearMap.comp_apply,e,map_zero,LinearMap.add_apply,LinearMap.neg_apply,
    LinearMap.comp_apply,quadratic_word] at H
  simpa [splits,h.empty] using H.symm

def unaryLift (h : Taylor M W d p) (m : ∀ a, M.m [a] = 0) (q : ℤ) : Top k M.g q →ₗ[k] At.cycles W d (q+1) :=
  (p.comp (letter.comp (out k M.g q))).codRestrict _ (by
    intro x
    have e : out k M.g q x =
        (out k M.g q x).sum (fun a r => r • Finsupp.single a 1) := by
      simp only [Finsupp.smul_single',mul_one,Finsupp.sum_single]
    rw [LinearMap.comp_apply,LinearMap.comp_apply,e,map_finsuppSum,map_finsuppSum,Finsupp.sum]
    apply Submodule.sum_mem
    intro a ha
    rw [Finsupp.smul_single',mul_one,letter_single,map_smul]
    apply Submodule.smul_mem
    exact ⟨by simpa [degree,out_weight x ha] using h.grade [a], unary_cycle h m a⟩)

def classes (h : Taylor M W d p) (m : ∀ a, M.m [a] = 0) (q : ℤ) : Top k M.g q →ₗ[k] At.H W d (q+1) :=
  (At.boundaries W d (q+1)).mkQ.comp (unaryLift h m q)

structure AlgebraDG (k : Type u) [Field k] where
  T : Type u
  [ring : Ring T]
  [alg : Algebra k T]
  W : ℤ → Submodule k T
  d : T →ₗ[k] T
  valid : Laws W d

attribute [instance] AlgebraDG.ring AlgebraDG.alg

/-- The external input. The unit is a genuine strictly unital map, and
the adjunction equality is required on *every* Taylor coefficient. -/
structure Envelope (M : Model k A R) (m : ∀ a, M.m [a] = 0) where
  D : AlgebraDG k
  η : Words k A →ₗ[k] D.T
  morphism : Taylor M D.W D.d η
  quasi : ∀ q, Function.Bijective (classes morphism m q)
  adjunction : ∀ {Y : Type u} [Ring Y] [Algebra k Y] {V : ℤ → Submodule k Y} {e : Y →ₗ[k] Y},
    Laws V e → ∀ (τ : Words k A →ₗ[k] Y), Taylor M V e τ →
    ∃! f : StrictDG D.W D.d V e, f.alg.toLinearMap.comp η = τ

/-- COS, Remark 3.3 and Proposition 3.5 restricted to this source.
No postulated quasi-isomorphism of targets, and no hypothesis about
the effect on H⁰ of either adjoint, occurs in this statement. -/
def HasEnvelope (M : Model k A R) (m : ∀ a, M.m [a] = 0) : Prop :=
  Nonempty (Envelope M m)

end HigherReconstruction.HHPrimitive.COS
