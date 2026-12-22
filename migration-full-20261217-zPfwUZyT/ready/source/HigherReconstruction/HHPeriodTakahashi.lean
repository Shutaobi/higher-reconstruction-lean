import HigherReconstruction.HHPeriodClosed
import HigherReconstruction.HHPeriodDG

/-!
# §2 (iv) ⇒ (i) and §4.2: cutting by Takahashi support

The intended external application is a singular complete local
hypersurface k[[z₁,…,zₙ]]/(F), 0 ≠ F ∈ m², over an algebraically closed
field of characteristic zero. We do not assert the classification for
arbitrary Noetherian local rings. Instead its exact single-generator
content (Takahashi, Theorem 6.6), the MCM realization of endomorphisms,
and the residue object are separate typed inputs. No identification
of the finite-End objects with the residue thick closure is assumed.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsNoetherianRing R] [IsLocalRing R]
  {O : Type v} {C : Cat.{u} O} [Enriched k C]

def thickOf (C : Cat.{u} O) (X Y : O) : Prop :=
  ∀ P : O → Prop, C.Thick P → P X → P Y

theorem thick_trans {X Y Z : O} (h : C.thickOf X Y) (l : C.thickOf Y Z) :
    C.thickOf X Z := fun P t x => l P t (h P t x)

structure Rep (k R : Type u) [Field k] [CommRing R] [Algebra k R] (O : Type v) where
  T : O → Type u
  [add (X : O) : AddCommGroup (T X)]
  [mod (X : O) : Module R (T X)]
  [vec (X : O) : Module k (T X)]
  [tower (X : O) : IsScalarTower k R (T X)]
  [finite (X : O) : Module.Finite R (T X)]
  freeCover (X : O) : Support.Cover R (T X)

attribute [instance] Rep.add Rep.mod Rep.vec Rep.tower Rep.finite

namespace Rep
variable (ρ : Rep k R O)

def nf (X : O) := Support.nonfree R (ρ.T X)

/-- Comparison for H⁰ of stable Hom under the MCM realization. -/
def StableEnd (C : Cat.{u} O) [Enriched k C] :=
  ∀ X : O, C.space k X X 0 ≃ₗ[k] (ρ.freeCover X).stable

/-- The order statement from the hypersurface classification. -/
def Takahashi (C : Cat.{u} O) : Prop :=
  ∀ X Y : O, C.thickOf X Y ↔ ρ.nf Y ⊆ ρ.nf X

/-- The chosen MCM representative need not be the module k. Its stable
identity comes from that of R/m, and is nonzero in the singular case. -/
structure Residue (K : O) where
  act : Module.End R (R ⧸ IsLocalRing.maximalIdeal R) →ₗ[R] (ρ.freeCover K).stable
  unit : act LinearMap.id = (ρ.freeCover K).identity
  nz : (ρ.freeCover K).identity ≠ 0

variable {ρ} {K M : O}

theorem Residue.nf_eq (a : ρ.Residue K) :
    ρ.nf K = {IsLocalRing.maximalIdeal R} :=
  (ρ.freeCover K).residue_support a.act a.unit a.nz

omit [Enriched k C] in
theorem Residue.subset (a : ρ.Residue K) (t : ρ.Takahashi C)
    (non : ¬ Module.Free R (ρ.T M)) : ∀ Y, C.thickOf K Y → C.thickOf M Y := by
  have p : C.thickOf M K := by
    apply (t M K).mpr
    rw [a.nf_eq]
    exact Set.singleton_subset_iff.mpr (Support.Cover.closed_nonfree non)
  exact fun _ h => thick_trans p h

theorem finite_support [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
    (h : ρ.StableEnd C) (X : O) :
    C.FiniteEnd k X ↔ ρ.nf X ⊆ {IsLocalRing.maximalIdeal R} := by
  rw [nf,← (ρ.freeCover X).finite_iff_nonfree k]
  unfold FiniteEnd
  constructor
  · intro _
    exact FiniteDimensional.of_injective (h X).symm.toLinearMap (h X).symm.injective
  · intro _
    exact FiniteDimensional.of_injective (h X).toLinearMap (h X).injective

theorem cut [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
    (a : ρ.Residue K) (t : ρ.Takahashi C) (h : ρ.StableEnd C) (X : O) :
    C.FiniteEnd k X ↔ C.thickOf K X := by
  rw [finite_support h,t,a.nf_eq]

theorem nested_cut [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
    (a : ρ.Residue K) (t : ρ.Takahashi C) (h : ρ.StableEnd C) (X : Subtype (C.thickOf M)) :
    (C.full (C.thickOf M)).FiniteEnd k X ↔ C.thickOf K X.val :=
  cut a t h X.val

end Rep
end Cat

end HigherReconstruction.Periodic
