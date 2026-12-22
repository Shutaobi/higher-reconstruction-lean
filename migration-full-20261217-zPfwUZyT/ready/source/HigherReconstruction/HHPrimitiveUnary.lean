import HigherReconstruction.HHPrimitiveBinary
import HigherReconstruction.HHPrimitiveTranslate

/-!
# §4: critical unary maps are actual bimodule homomorphisms

The assumption on R is just surjectivity of the degree-zero projection
of the source, together with the description of the two layer actions
as products. Intertwining for every strict lift then follows from its
chain identity, the unchanged degree-zero map and the arity-two formula.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
open scoped TensorProduct

universe u
variable {k R A B X : Type u} [Field k] [Ring R] [Algebra k R]
  {g : A → ℤ} {h : B → ℤ} {q : ℤ} {M : Model k A R}
  {n : Arrays k B B} {c f : Arrays k A B} {u' : B}

/-- Assemble the two commuting actions into genuine enveloping
linearity by induction over arbitrary tensor sums. -/
def envLift {U V : Type u} [AddCommGroup U] [Module k U] [Module (Env k R) U]
    [IsScalarTower k (Env k R) U] [AddCommGroup V] [Module k V] [Module (Env k R) V]
    [IsScalarTower k (Env k R) V] (L : U →ₗ[k] V)
    (hl : ∀ r x, L ((actions k R U).left r x) = (actions k R V).left r (L x))
    (hr : ∀ r x, L ((actions k R U).right r x) = (actions k R V).right r (L x)) :
    U →ₗ[Env k R] V where
  toFun := L
  map_add' := L.map_add
  map_smul' b x := by
    change L (b • x) = b • L x
    induction b using TensorProduct.induction_on with
    | zero =>
      exact (congrArg L (zero_smul (Env k R) x)).trans
        ((map_zero L).trans (zero_smul (Env k R) (L x)).symm)
    | add b d hb hd => rw [add_smul,map_add,hb,hd,add_smul]
    | tmul r t =>
      have e : (r ⊗ₜ[k] t) = rightIncl k R t * leftIncl k R r := by
        change _ = ((1:R) ⊗ₜ[k] t) * (r ⊗ₜ[k] (1:Rᵐᵒᵖ))
        rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]
      rw [e, mul_smul, mul_smul]
      change L ((actions k R U).right t.unop ((actions k R U).left r x)) =
        (actions k R V).right t.unop ((actions k R V).left r (L x))
      rw [hr,hl]

def topUnary (q : ℤ) (gc : Graded g h c) : Top k g q →ₗ[k] Top k h q :=
  ((unary c).comp (out k g q)).codRestrict (Top k h q) fun x => by
    apply combination_mem
    intro a ha
    apply (Finsupp.mem_supported k _).mpr
    intro b hb
    have eq := gc [a] (by simp) b hb
    simp only [degree,List.map_singleton,List.sum_singleton] at eq
    exact eq.trans (out_weight x ha)

theorem top_unary_apply (gc : Graded g h c) (x : Top k g q) :
    out k h q (topUnary q gc x) = unary c (out k g q x) := rfl

/-- Evaluation on the entire suspended layer, not just its basis. -/
def evOne [AddCommGroup X] [Module k X] {u₀ : A}
    (z : cochains k X g u₀ (-q)) : Top k g q →ₗ[k] X :=
  z.val.comp (letter.comp (out k g q))

theorem top_translation (gc : Graded M.g h c)
    (z : cochains k (Top k h q) M.g M.u (-q))
    (gz : Graded M.g h (c + coords (M := M) z)) :
    topUnary q gz = topUnary q gc + evOne z := by
  have eq : unary (c + coords (M := M) z) =
      unary c + (out k h q).comp (z.val.comp letter) := by
    apply Finsupp.lhom_ext
    intro a r
    simp only [unary,Finsupp.linearCombination_single,Pi.add_apply,coords,
      LinearMap.add_apply, LinearMap.comp_apply,letter_single,map_smul,smul_add]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change unary (c + coords (M := M) z) (out k M.g q x) =
    (unary c + (out k h q).comp (z.val.comp letter)) (out k M.g q x)
  rw [eq]

theorem proj_ext [AddCommGroup X] [Module k X] (onto : Function.Surjective M.proj)
    (L H : R →ₗ[k] X)
    (eq : ∀ a, M.g a = -1 → L (M.proj (Finsupp.single a 1)) = H (M.proj (Finsupp.single a 1))) :
    L = H := by
  have hq : L.comp M.proj = H.comp M.proj := by
    apply Finsupp.lhom_ext
    intro a r
    have ha : r • (Finsupp.single a (1:k)) = Finsupp.single a r := by
      rw [Finsupp.smul_single',mul_one]
    rw [← ha, map_smul, map_smul,LinearMap.comp_apply,LinearMap.comp_apply]
    by_cases h : M.g a = -1
    · rw [eq a h]
    · rw [M.projGrade a h, map_zero, map_zero]
  apply LinearMap.ext
  intro r
  obtain ⟨x,rfl⟩ := onto r
  exact LinearMap.congr_fun hq x

namespace StageData
variable (s : StageData M h q n f u')
  (F : StrictLifts M.g h q M.u M.m n f u')

include s in
theorem zero_unchanged (a : A) (ha : M.g a = -1) : F.val [a] = f [a] := by
  let t := differenceCorrection M.g h q M.u M.m n f u' s.deep s.bottom s.unit'.degree_unit
    s.gf s.empty s.strict.higher s.strict.unit F.val F.property
  have ht : t.val [a] = 0 := by
    ext b
    by_contra ne
    have hx := correction_weight t (w := [a]) (b := b)
      (Finsupp.mem_support_iff.mpr (by simpa using ne))
    have hd := s.deep
    simp [degree, ha] at hx
    omega
  change F.val [a] - letterCut h (q+1) (f [a]) = 0 at ht
  rw [letterCut_fixed h (q+1) (f [a]) (fun b hb => by
    have hx := s.gf [a] (by simp) b hb
    have hd := s.deep
    simp [degree,ha] at hx
    omega)] at ht
  exact sub_eq_zero.mp ht

end StageData

variable [Module (Env k R) (Top k M.g q)] [IsScalarTower k (Env k R) (Top k M.g q)]
  [Module (Env k R) (Top k h q)] [IsScalarTower k (Env k R) (Top k h q)]

structure SourceActions (M : Model k A R) (q : ℤ)
    [Module (Env k R) (Top k M.g q)] [IsScalarTower k (Env k R) (Top k M.g q)] : Prop where
  onto : Function.Surjective M.proj
  left : ∀ a, M.g a = -1 → ∀ x : Top k M.g q,
    targetPair M.g M.m (Finsupp.single a 1) (out k M.g q x) =
      out k M.g q ((actions k R (Top k M.g q)).left (M.proj (Finsupp.single a 1)) x)
  right : ∀ a, M.g a = -1 → ∀ x : Top k M.g q,
    targetPair M.g M.m (out k M.g q x) (Finsupp.single a 1) =
      out k M.g q ((actions k R (Top k M.g q)).right (M.proj (Finsupp.single a 1)) x)

namespace StageData
variable (s : StageData M h q n f u') (a₁ : SourceActions M q)
  (a₂ : PulledActions (h := h) (q := q) M n f)
  (F : StrictLifts M.g h q M.u M.m n f u')

include s a₁ a₂ in
theorem unary_left (r : R) (x : Top k M.g q) :
    topUnary q F.property.grade ((actions k R (Top k M.g q)).left r x) =
      (actions k R (Top k h q)).left r (topUnary q F.property.grade x) := by
  let U := topUnary q F.property.grade
  have eq := proj_ext a₁.onto
    (U.comp ((actions k R (Top k M.g q)).left.flip x))
    ((actions k R (Top k h q)).left.flip (U x)) (fun a ha => by
      apply Subtype.ext
      simp only [U, LinearMap.comp_apply,LinearMap.flip_apply]
      change out k h q (topUnary q F.property.grade _) = out k h q _
      rw [top_unary_apply, ← a₁.left a ha, ← a₂.left a ha, top_unary_apply,
        unary_product s.minimal s.unit'.unary_zero F.property.grade F.property.chain,
        unary_single,s.zero_unchanged F a ha])
  exact LinearMap.congr_fun eq r

include s a₁ a₂ in
theorem unary_right (r : R) (x : Top k M.g q) :
    topUnary q F.property.grade ((actions k R (Top k M.g q)).right r x) =
      (actions k R (Top k h q)).right r (topUnary q F.property.grade x) := by
  let U := topUnary q F.property.grade
  have eq := proj_ext a₁.onto
    (U.comp ((actions k R (Top k M.g q)).right.flip x))
    ((actions k R (Top k h q)).right.flip (U x)) (fun a ha => by
      apply Subtype.ext
      simp only [U, LinearMap.comp_apply,LinearMap.flip_apply]
      change out k h q (topUnary q F.property.grade _) = out k h q _
      rw [top_unary_apply, ← a₁.right a ha, ← a₂.right a ha, top_unary_apply,
        unary_product s.minimal s.unit'.unary_zero F.property.grade F.property.chain,
        unary_single,s.zero_unchanged F a ha])
  exact LinearMap.congr_fun eq r

/-- The actual map on the critical layer, linear for the whole
enveloping algebra, not just the left copy of R. -/
def layerMap : Top k M.g q →ₗ[Env k R] Top k h q :=
  envLift (topUnary q F.property.grade) (s.unary_left a₁ a₂ F) (s.unary_right a₁ a₂ F)

#print axioms envLift
#print axioms top_translation
#print axioms zero_unchanged
#print axioms unary_left
#print axioms unary_right
#print axioms layerMap
end StageData
end HigherReconstruction.HHPrimitive

