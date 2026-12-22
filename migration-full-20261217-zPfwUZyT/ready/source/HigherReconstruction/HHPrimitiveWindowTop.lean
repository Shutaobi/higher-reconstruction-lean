import HigherReconstruction.HHPrimitiveProjection
import HigherReconstruction.HHPrimitiveNatural
import Mathlib.RingTheory.Noetherian.Orzech

/-!
# §4: the critical layer under projection and actual Hopficity

The graded section is only used to prove bijectivity. Linearity of
the projection on the layer comes from the differential of the
pulled-back extension of the identity bimodule map.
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


theorem read_letter_eq {x y : Letters k A} (h : letter x = letter y) : x = y := by
  have hx : corestrict (letter x) = x := LinearMap.congr_fun Model.corestrict_letter_id x
  have hy : corestrict (letter y) = y := LinearMap.congr_fun Model.corestrict_letter_id y
  rw [h,hy] at hx
  exact hx.symm

theorem Window.top_bijective (w : Window M N q) : Function.Bijective (topUnary q w.proj.grade) := by
  have l : Function.LeftInverse (topUnary q w.gr) (topUnary q w.proj.grade) := by
    intro x
    apply Subtype.ext
    apply read_letter_eq
    change letter (unary w.j (unary w.proj.f (out k M.g q x))) = letter (out k M.g q x)
    rw [← expand_letter,← expand_letter,← LinearMap.comp_apply,w.jp]
    change diagonal (letterCut M.g q) (letter (out k M.g q x)) = _
    rw [diagonal_letter,letterCut_fixed _ _ _ (fun _ ha => (out_weight x ha).ge)]
  have r : Function.RightInverse (topUnary q w.gr) (topUnary q w.proj.grade) := by
    intro x
    apply Subtype.ext
    apply read_letter_eq
    change letter (unary w.proj.f (unary w.j (out k N.g q x))) = letter (out k N.g q x)
    rw [← expand_letter,← expand_letter,← LinearMap.comp_apply,w.pj,LinearMap.id_apply]
  exact ⟨l.injective,r.surjective⟩

section
variable [Module (Env k R) (Top k M.g q)] [IsScalarTower k (Env k R) (Top k M.g q)]
  [Module (Env k R) (Top k N.g q)] [IsScalarTower k (Env k R) (Top k N.g q)]
  (a₁ : SourceActions M q) (a₂ : SourceActions N q)
  (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0) (deep : q ≤ -2)

include a₁ a₂ m n deep in
theorem layer_linear (t : Transition M N) :
    ∃ f : Top k M.g q →ₗ[Env k R] Top k N.g q, f.restrictScalars k = topUnary q t.grade := by
  let D := actions k R (Top k N.g q)
  let y : Top k N.g q →ₗ[Env k R] Top k N.g q := LinearMap.id
  let z := extension deep y
  have hz : Below N q (d N D (-q) z) := below_d_of_bimodule a₂ n deep z y (eta_ev deep _).symm
  let v := pull t.grade t.strict (-q) z
  have hv : Below M q (d M D (-q) v) := by
    unfold v
    rw [d_pull M D N t.grade t.strict t.id0 t.amap]
    exact below_pull t.grade t.strict _ hz
  refine ⟨asLayer a₁ m deep v hv, ?_⟩
  change evOne (pull t.grade t.strict (-q) z) = _
  rw [evOne_pull t.grade t.strict,show evOne z = y.restrictScalars k from eta_ev deep _]
  exact LinearMap.ext fun _ => rfl

def Window.topEquiv (w : Window M N q) : Top k M.g q ≃ₗ[Env k R] Top k N.g q := by
  let h := layer_linear a₁ a₂ m n deep w.proj
  apply LinearEquiv.ofBijective (Classical.choose h)
  change Function.Bijective ((Classical.choose h).restrictScalars k)
  rw [Classical.choose_spec h]
  exact w.top_bijective

theorem Window.topEquiv_apply (w : Window M N q) (x : Top k M.g q) :
    w.topEquiv a₁ a₂ m n deep x = topUnary q w.proj.grade x :=
  LinearMap.congr_fun (Classical.choose_spec (layer_linear a₁ a₂ m n deep w.proj)) x

end

variable {Y : Type u} [AddCommGroup Y]
  [Module (Env k R) X] [IsScalarTower k (Env k R) X]
  [Module (Env k R) Y]

omit [Module k X] [IsScalarTower k (Env k R) X] in
theorem finite_transfer (finite : letI := leftModule k R X; Module.Finite R X)
    (e : X ≃ₗ[Env k R] Y) : letI := leftModule k R Y; Module.Finite R Y := by
  letI := leftModule k R X
  letI := leftModule k R Y
  letI : Module.Finite R X := finite
  let h : X →ₗ[R] Y :=
    { toFun := e
      map_add' := e.map_add
      map_smul' := fun r x => e.map_smul (leftIncl k R r) x }
  exact Module.Finite.of_surjective h e.surjective

theorem opposite_surjections (Z : Type u) [CommRing Z] [Algebra k Z] [Algebra Z R]
    [IsScalarTower k Z R] [IsNoetherianRing Z] [Module.Finite Z R]
    (finite : letI := leftModule k R X; Module.Finite R X)
    (f : X →ₗ[Env k R] Y) (g : Y →ₗ[Env k R] X)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Bijective f := by
  obtain ⟨a,tk,_,fin,tower⟩ := central_data k R Z X finite
  let h := (g.comp f).restrictScalars Z
  have inj := IsNoetherian.injective_of_surjective_endomorphism h (hg.comp hf)
  exact ⟨fun _ _ e => inj (congrArg g e),hf⟩

#print axioms Window.top_bijective
#print axioms layer_linear
#print axioms Window.topEquiv_apply
#print axioms opposite_surjections
end HigherReconstruction.HHPrimitive

