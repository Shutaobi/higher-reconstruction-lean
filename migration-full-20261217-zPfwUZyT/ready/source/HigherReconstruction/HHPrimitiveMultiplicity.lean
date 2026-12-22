import HigherReconstruction.HHPrimitiveNatural
import HigherReconstruction.HHPrimitiveSurject

/-!
# §4.4: critical multiplicities in terms of actual cohomology

The unsigned identity Hom + HHᵈ(P) = HHᵈ(E) + HHᵈ⁺¹(P) avoids
truncated subtraction. Neither finiteness of the two lower groups
nor the vanishing of an arbitrary truncated bar is presumed.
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


/-- Vanishing on the full model, in degree p+1. -/
def Vanishes (M : Model k A R) (D : Actions k R X) (p : ℤ) : Prop :=
  ∀ z, d M D (p+1) z = 0 → ∃ v, d M D p v = z

theorem vanishes_iff :
    Vanishes M D p ↔ Subsingleton ((linearBar M D).H p) := by
  let π := (LinearMap.range ((linearBar M D).boundary p)).mkQ
  constructor
  · intro h
    suffices ∀ x : (linearBar M D).H p, x = 0 from
      ⟨fun x y => (this x).trans (this y).symm⟩
    intro x
    obtain ⟨v,rfl⟩ := Submodule.mkQ_surjective _ x
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    obtain ⟨y,hy⟩ := h v.val (LinearMap.mem_ker.mp v.property)
    exact ⟨y,Subtype.ext hy⟩
  · intro h z hz
    let v : LinearMap.ker ((linearBar M D).d (p+1)) := ⟨z,LinearMap.mem_ker.mpr hz⟩
    obtain ⟨y,hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp (show π v = 0 from h.elim _ _)
    have e := congrArg Subtype.val hy
    exact ⟨y,e⟩

/-- A numerical corollary of exactness, not a rank hypothesis. -/
theorem balance {U V W Y : Type u} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup Y] [Module k U] [Module k V] [Module k W] [Module k Y]
    (f : U →ₗ[k] V) (g : V →ₗ[k] W) (h : W →ₗ[k] Y)
    [FiniteDimensional k V] [FiniteDimensional k W]
    (inj : Function.Injective f) (ex₁ : LinearMap.range f = LinearMap.ker g)
    (ex₂ : LinearMap.range g = LinearMap.ker h) (sur : Function.Surjective h) :
    FiniteDimensional k U ∧ FiniteDimensional k Y ∧
    Module.finrank k W + Module.finrank k U = Module.finrank k V + Module.finrank k Y := by
  refine ⟨Module.Finite.of_injective f inj,Module.Finite.of_surjective h sur,?_⟩
  have eg := g.finrank_range_add_finrank_ker
  have eh := h.finrank_range_add_finrank_ker
  rw [← ex₁,← (LinearEquiv.ofInjective f inj).finrank_eq] at eg
  rw [← ex₂,LinearMap.range_eq_top.mpr sur,finrank_top] at eh
  omega

variable [Module (Env k R) (Top k M.g q)] [IsScalarTower k (Env k R) (Top k M.g q)]
  [Module (Env k R) X] [IsScalarTower k (Env k R) X]
  (a₁ : SourceActions M q) (minimal : ∀ a, M.m [a] = 0) (deep : q ≤ -2)

theorem connect_surjective (van : Vanishes M (actions k R X) (-q)) :
    Function.Surjective (connect (X := X) a₁ minimal deep) := by
  rw [← LinearMap.range_eq_top,connect_incl_exact,eq_top_iff]
  intro z _
  exact LinearMap.mem_ker.mpr (vanishes_iff.mp van |>.elim _ _)

include a₁ in
theorem multiplicity
    (hp : p+1 = -q)
    [FiniteDimensional k ((linearBar M (actions k R X)).H p)]
    [FiniteDimensional k (Top k M.g q →ₗ[Env k R] X)]
    (van : Vanishes M (actions k R X) (-q)) :
    FiniteDimensional k ((lower M (actions k R X) minimal deep).H p) ∧
    FiniteDimensional k ((lower M (actions k R X) minimal deep).H (-q)) ∧
    Module.finrank k (Top k M.g q →ₗ[Env k R] X) +
    Module.finrank k ((lower M (actions k R X) minimal deep).H p) =
    Module.finrank k ((linearBar M (actions k R X)).H p) +
    Module.finrank k ((lower M (actions k R X) minimal deep).H (-q)) :=
  balance ((incl M (actions k R X) minimal deep).onH p) (onEv a₁ minimal deep hp)
    (connect a₁ minimal deep) (incl_injective minimal deep (by omega))
    (incl_ev_exact a₁ minimal deep hp)
    ((range_onEv a₁ minimal deep hp).trans (eval_connect_exact a₁ minimal deep))
    (connect_surjective a₁ minimal deep van)

variable [Module (Env k R) (Top k N.g q)] [IsScalarTower k (Env k R) (Top k N.g q)]

include a₁ minimal deep in
theorem matrix_iff (aN : SourceActions N q) (n : ∀ b, N.m [b] = 0)
    (l : LowerArrow M N q) (g : LowerArrow N M q) (inv : l.Retracts g) (inv' : g.Retracts l)
    (hp : p+1 = -q) [FiniteDimensional k X]
    (fm : letI := leftModule k R (Top k M.g q); Module.Finite R (Top k M.g q))
    (fn : letI := leftModule k R (Top k N.g q); Module.Finite R (Top k N.g q))
    [FiniteDimensional k ((linearBar M (actions k R X)).H p)]
    [FiniteDimensional k ((linearBar N (actions k R X)).H p)]
    (vm : Vanishes M (actions k R X) (-q)) (vn : Vanishes N (actions k R X) (-q)) :
    Module.finrank k (Top k N.g q →ₗ[Env k R] X) = Module.finrank k (Top k M.g q →ₗ[Env k R] X) ↔
    Module.finrank k ((linearBar N (actions k R X)).H p) =
      Module.finrank k ((linearBar M (actions k R X)).H p) := by
  letI := finite_enveloping (k := k) (R := R) (V := Top k M.g q) fm
  letI := finite_enveloping (k := k) (R := R) (V := Top k N.g q) fn
  letI := finite_Hom_left (k := k) (B := Env k R) (V := Top k M.g q) (F := X)
  letI := finite_Hom_left (k := k) (B := Env k R) (V := Top k N.g q) (F := X)
  have em := (multiplicity a₁ minimal deep hp vm).2.2
  have en := (multiplicity aN n deep hp vn).2.2
  have ed := (l.equiv g minimal n deep (actions k R X) inv inv' p).finrank_eq
  have ed' := (l.equiv g minimal n deep (actions k R X) inv inv' (-q)).finrank_eq
  omega

#print axioms vanishes_iff
#print axioms balance
#print axioms connect_surjective
#print axioms multiplicity
#print axioms matrix_iff
end HigherReconstruction.HHPrimitive

