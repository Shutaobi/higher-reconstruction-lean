import HigherReconstruction.HHBCArrow

/-! A resolution-level statement of fully faithful derived restriction.
The source K-projective objects and the change of resolution are arbitrary.
No bimodule over H⁰, finiteness, bar, CY, or distinguished simple appears. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.BCL
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone HigherReconstruction.HHPrimitive
open scoped TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
variable {k Λ A Q R B I S T X Y Z : Type u} [Field k]
  [Ring Λ] [Algebra k Λ] [Ring R] [Algebra k R] [Ring A] [Algebra k A]
  [Ring Q] [Algebra k Q]
  {M : Model k B R} {N : Model k I A} {D : DGSide M Λ} {P : DGSide N Q}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z] [AddCommGroup S] [Module k S]
  [AddCommGroup T] [Module k T]

variable (V : Target P X) (W : Target P Y)

def HomD (p : ℤ) (f : X →ₗ[k] Y) : X →ₗ[k] Y :=
  W.δ.comp f - koszulSign k p • f.comp V.δ

def Cycle (p : ℤ) (f : X →ₗ[k] Y) : Prop :=
  V.GrMap W p f ∧ HomD V W p f = 0

def Null (p : ℤ) (f : X →ₗ[k] Y) : Prop :=
  ∃ g : X →ₗ[k] Y, V.GrMap W p g ∧ HomD V W p g = f

/-- Both directions of the actual cohomology comparison for a
homogeneous chain map: reflection of boundaries and lifting cycles. -/
structure QIso (f : X →ₗ[k] Y) : Prop where
  right : ∀ x a, f (V.action.act a x) = W.action.act a (f x)
  grade : ∀ i x, x ∈ V.weight i → f x ∈ W.weight i
  chain : ∀ x, W.δ (f x) = f (V.δ x)
  lift : ∀ i y, y ∈ W.weight i → W.δ y = 0 →
    ∃ x ∈ V.weight i, V.δ x = 0 ∧ ∃ z ∈ W.weight (i-1), W.δ z = y-f x
  reflect : ∀ i x, x ∈ V.weight i → V.δ x = 0 →
    (∃ z ∈ W.weight (i-1), W.δ z = f x) →
    ∃ z ∈ V.weight (i-1), V.δ z = x

/-- A lift and reflection of null homotopies, i.e. full faithfulness
on unbounded right dg modules. Here p indexes boundaries and p+1 cycles.
Neither a linear equivalence between Ext groups nor K-projectivity of
a restricted object is assumed. -/
def FullyFaithful (j : Arrow D P) : Prop :=
  ∀ (X Y Z : Type u) [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z]
    (V : Target P X) (W : Target P Y) (L : Target D Z),
    DirectSum.IsInternal V.weight → DirectSum.IsInternal W.weight →
    DirectSum.IsInternal L.weight → V.KProjective → L.KProjective →
    ∀ (l : Z →ₗ[k] X), QIso L (j.pull V) l → ∀ (p : ℤ),
    (∀ g : Z →ₗ[k] Y, Cycle L (j.pull W) (p+1) g →
      ∃ f : X →ₗ[k] Y, Cycle V W (p+1) f ∧ Null L (j.pull W) p (g-f.comp l)) ∧
    (∀ f : X →ₗ[k] Y, Cycle V W (p+1) f →
      Null L (j.pull W) p (f.comp l) → Null V W p f)

theorem closed_after_pull (j : Arrow D P) {L : Target D Z}
    {l : Z →ₗ[k] X} (hl : QIso L (j.pull V) l)
    {p : ℤ} {f : X →ₗ[k] Y} (h : Cycle V W p f) :
    Cycle L (j.pull W) p (f.comp l) := by
  constructor
  · refine ⟨?_,fun i x hx => h.1.2 i _ (hl.grade i x hx)⟩
    intro x a
    rw [LinearMap.comp_apply,hl.right]
    exact h.1.1 _ (j.alg a)
  apply LinearMap.ext
  intro z
  have eq := LinearMap.congr_fun h.2 (l z)
  simp only [HomD,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,
    LinearMap.zero_apply] at eq ⊢
  rw [← hl.chain]
  exact eq

#print axioms closed_after_pull
end HigherReconstruction.PeifferBar.NCCR.BCL
end
