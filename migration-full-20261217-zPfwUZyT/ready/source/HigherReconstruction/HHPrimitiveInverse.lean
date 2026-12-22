import HigherReconstruction.HHPrimitiveCoal
import HigherReconstruction.HHPrimitiveWindowTop

/-!
# §4: invert the actual Taylor map, not just its unary coefficient

No finite alphabet or uniform lower degree bound is needed.  The first
part assembles the inverses in every degree by the universal property of
free modules; the second uses the length-triangular inverse, and proves
that it is a normalized, H⁰-preserving coalgebra map with recoverable
Taylor coefficients.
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


variable {g : A → ℤ} {h : B → ℤ} {c : Arrays k A B}

def assemble (T : ∀ r, Top k g r →ₗ[k] Top k h r) : Letters k A →ₗ[k] Letters k B :=
  Finsupp.linearCombination k fun a => out k h (g a) (T (g a) (basisQ k g _ a rfl))

theorem assemble_layer (T : ∀ r, Top k g r →ₗ[k] Top k h r) (r : ℤ) (x : Top k g r) :
    assemble T (out k g r x) = out k h r (T r x) := by
  have eq : (assemble T).comp (out k g r) = (out k h r).comp (T r) := by
    apply top_ext
    intro a ha
    subst r
    change Finsupp.linearCombination k _ (Finsupp.single a 1) = _
    rw [Finsupp.linearCombination_single,one_smul]
    rfl
  exact LinearMap.congr_fun eq x

theorem layer_ext {U V : Letters k A →ₗ[k] Letters k B}
    (test : ∀ r (x : Top k g r), U (out k g r x) = V (out k g r x)) : U = V := by
  apply Finsupp.lhom_ext
  intro a t
  rw [show Finsupp.single a t = t • Finsupp.single a (1:k) by
    rw [Finsupp.smul_single',mul_one],map_smul,map_smul]
  exact congrArg (fun x => t • x) (test _ (basisQ k g _ a rfl))

set_option maxHeartbeats 680000 in
theorem unary_bijective (gr : Graded g h c)
    (layers : ∀ r, Function.Bijective (topUnary r gr)) : Function.Bijective (unary c) := by
  let e := fun r => LinearEquiv.ofBijective (topUnary r gr) (layers r)
  let inv := assemble (fun r => (e r).symm.toLinearMap)
  have l : inv.comp (unary c) = LinearMap.id := by
    apply layer_ext (g := g)
    intro r x
    exact (assemble_layer (fun i => (e i).symm.toLinearMap) r (e r x)).trans
      (congrArg (out k g r) ((e r).symm_apply_apply x))
  have r : (unary c).comp inv = LinearMap.id := by
    apply layer_ext (g := h)
    intro r x
    exact (congrArg (unary c) (assemble_layer (fun i => (e i).symm.toLinearMap) r x)).trans
      (congrArg (out k h r) ((e r).apply_symm_apply x))
  exact ⟨(show Function.LeftInverse inv (unary c) from fun x => LinearMap.congr_fun l x).injective,
    (show Function.RightInverse inv (unary c) from fun x => LinearMap.congr_fun r x).surjective⟩

namespace Coal

theorem inverse {F : Words k A →ₗ[k] Words k B} (f : Coal M N F)
    (bij : Function.Bijective (unary (extract F))) :
    ∃ G : Words k B →ₗ[k] Words k A, Coal N M G ∧
      G.comp F = LinearMap.id ∧ F.comp G = LinearMap.id := by
  let c := extract F
  let u := LinearEquiv.ofBijective (unary c) bij
  have diag : ∀ a, c [a] = u (Finsupp.single a 1) := fun a => (unary_single c a).symm
  let E := inverseIso c u diag
  let G := E.symm.toLinearMap
  have same : E.toLinearMap = F := f.expand_eq
  have r : F.comp G = LinearMap.id := by
    rw [← same]
    exact LinearMap.ext fun x => E.apply_symm_apply x
  have l : G.comp F = LinearMap.id := by
    rw [← same]
    exact LinearMap.ext fun x => E.symm_apply_apply x
  refine ⟨G,?_,l,r⟩
  exact {
    one := inverse_coaugmentation c u diag
    comul := LinearMap.ext (inverse_is_coalgebra c u diag)
    wt := fun j => LinearMap.ext (inverse_commutes_project c M.g N.g f.grade u diag j)
    unit := inverse_unit c u diag f.strict.unit
    deg := inverse_preserves_degenerate c u diag f.strict.higher f.strict.unit
    tau := by rw [← f.tau,LinearMap.comp_assoc,r,LinearMap.comp_id] }

theorem inverse_transition (t : Transition M N) (z : t.f [] = 0)
    (bij : Function.Bijective (unary t.f)) :
    ∃ g : Transition N M, g.f [] = 0 ∧
      (expand g.f).comp (expand t.f) = LinearMap.id ∧
      (expand t.f).comp (expand g.f) = LinearMap.id := by
  have cf := of_array t.grade t.strict t.id0
  obtain ⟨G,cg,l,r⟩ := cf.inverse (by rw [extract_expand _ z]; exact bij)
  have chain : M.b.comp G = G.comp N.b := by
    calc
      _ = (G.comp (expand t.f)).comp (M.b.comp G) := by rw [l,LinearMap.id_comp]
      _ = G.comp N.b := by
        rw [LinearMap.comp_assoc,← LinearMap.comp_assoc G _ (expand t.f),← t.amap,
          LinearMap.comp_assoc _ _ N.b,r,LinearMap.comp_id]
  obtain ⟨g,eg,hg⟩ := cg.transition chain
  exact ⟨g,eg,by rw [hg,l],by rw [hg,r]⟩

end Coal
#print axioms unary_bijective
#print axioms Coal.inverse
#print axioms Coal.inverse_transition
end HigherReconstruction.HHPrimitive

