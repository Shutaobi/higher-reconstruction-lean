import HigherReconstruction.HHBarUnmarkCOS

/-! Canonaco–Ornaghi–Stellari, Def. 1.18(ii), (1.7) in arity one,
and Lemma 4.1. Keep only the arity-one boundary of the actual
strictification homotopy. Unchanged unary terms are derived
internally from the two genuine minimal differentials. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
universe u w

def COS41WithUnaryHomotopy31 (k : Type u) [Field k] : Prop :=
  ∀ {A B : Type w} {g : A → ℤ} {t : B → ℤ}
    {m : List A → Letters k A} {r : List B → Letters k B} {i : A} {j : B},
    UnitModel g i m → UnitModel t j r → SplitUnit k g i →
    ∀ (f : List A → Letters k B), f [] = 0 → Graded g t f →
    (expand f).comp (insertionBar g m) = (insertionBar t r).comp (expand f) →
    f [i] = Finsupp.single j 1 →
    ∃ F : List A → Letters k B, F [] = 0 ∧ Graded g t F ∧
      (expand F).comp (insertionBar g m) = (insertionBar t r).comp (expand F) ∧
      HigherReconstruction.HHBarMap.Strict i j F ∧
      ∃ H : Letters k A →ₗ[k] Letters k B, ∀ a,
        F [a] = f [a] + H (m [a]) + unary r (H (Finsupp.single a 1))

theorem originalCOSUnitModel_unaryZero31
    {k : Type u} [Field k] {A : Type w} {g : A → ℤ} {i : A} {m : List A → Letters k A}
    (s : UnitModel g i m) : unary m = 0 := by
  apply Finsupp.lhom_ext
  intro a c
  simp only [unary,Finsupp.linearCombination_single,s.minimal a,smul_zero,LinearMap.zero_apply]

theorem originalCOS41_of_unary_homotopy31 {k : Type u} [Field k]
    (published : COS41WithUnaryHomotopy31.{u,w} k) :
    COS41.{u,w} k := by
  intro A B g t m r i j s s' e f h₀ hg hc hi
  obtain ⟨F,F₀,Fg,Fc,Fs,H,hh⟩ := published s s' e f h₀ hg hc hi
  refine ⟨F,F₀,Fg,Fc,Fs,?_⟩
  intro a
  simpa only [s.minimal a,map_zero,originalCOSUnitModel_unaryZero31 s',
    LinearMap.zero_apply,add_zero] using hh a

#print axioms originalCOSUnitModel_unaryZero31
#print axioms originalCOS41_of_unary_homotopy31
end HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph
