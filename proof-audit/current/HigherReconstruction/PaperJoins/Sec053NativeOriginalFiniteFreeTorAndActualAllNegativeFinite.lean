import HigherReconstruction.CompletedBarAugmentedCone
import HigherReconstruction.PeifferSyzygy
import HigherReconstruction.HHBCKWordsFinite
import HigherReconstruction.PeifferMinusIsomorphism
import HigherReconstruction.PeifferOmegaFinite

/-! An ordinary finite-free resolution in *all* degrees; no global
dimension, eventual periodicity, or singularity category is used.
The Booth 3.2.4 interface below concerns the original literal h-adjoined
quotient, actual free-column modules and their actual Tor, not arbitrary
finiteness of the quotient. -/
noncomputable section
namespace HigherReconstruction.OriginalFiniteTorPC
open scoped TensorProduct
open CompletedBarAugmentedCone
universe u

variable (T : Type u) [CommRing T] [IsNoetherianRing T]

structure FiniteMod where
  carrier : Type u
  [add : AddCommGroup carrier]
  [mod : Module T carrier]
  [finite : Module.Finite T carrier]

attribute [instance] FiniteMod.add FiniteMod.mod FiniteMod.finite

structure FiniteCover (X : FiniteMod T) where
  rank : ℕ
  p : (Fin rank → T) →ₗ[T] X.carrier
  onto : Function.Surjective p

def cover (X : FiniteMod T) : FiniteCover T X :=
  let h := Module.Finite.exists_fin' T X.carrier
  { rank := Classical.choose h
    p := Classical.choose (Classical.choose_spec h)
    onto := Classical.choose_spec (Classical.choose_spec h) }

def next (X : FiniteMod T) : FiniteMod T where
  carrier := LinearMap.ker (cover T X).p
  add := inferInstance
  mod := inferInstance
  finite := Module.Finite.of_injective
    (LinearMap.ker (cover T X).p).subtype
    (LinearMap.ker (cover T X).p).subtype_injective

def syzygy (X : FiniteMod T) : ℕ → FiniteMod T
  | 0 => X
  | n+1 => next T (syzygy X n)

abbrev freeTerm (X : FiniteMod T) (n : ℕ) :=
  Fin (cover T (syzygy T X n)).rank → T

abbrev ontoSyz (X : FiniteMod T) (n : ℕ) :
    freeTerm T X n →ₗ[T] (syzygy T X n).carrier :=
  (cover T (syzygy T X n)).p

theorem ontoSyz_surj (X : FiniteMod T) (n : ℕ) :
    Function.Surjective (ontoSyz T X n) :=
  (cover T (syzygy T X n)).onto

def d (X : FiniteMod T) (n : ℕ) :
    freeTerm T X (n+1) →ₗ[T] freeTerm T X n :=
  (LinearMap.ker (ontoSyz T X n)).subtype.comp (ontoSyz T X (n+1))

theorem d_exact_ontoSyz (X : FiniteMod T) (n : ℕ) :
    Function.Exact (d T X n) (ontoSyz T X n) := by
  intro x
  constructor
  · intro hx
    let z : (syzygy T X (n+1)).carrier := (⟨x,hx⟩ : LinearMap.ker (ontoSyz T X n))
    obtain ⟨y,hy⟩ := ontoSyz_surj T X (n+1) z
    exact ⟨y, congrArg (fun w : LinearMap.ker (ontoSyz T X n) => w.val) hy⟩
  · rintro ⟨y,rfl⟩
    exact (ontoSyz T X (n+1) y).property

theorem exactResolution (X : FiniteMod T) :
    AugmentedExact (freeTerm T X) (d T X) (ontoSyz T X 0) := by
  refine ⟨ontoSyz_surj T X 0,d_exact_ontoSyz T X 0,?_⟩
  intro n x
  have h : d T X n x = 0 ↔ ontoSyz T X (n+1) x = 0 := by
    change (ontoSyz T X (n+1) x).val = 0 ↔ ontoSyz T X (n+1) x = 0
    exact ⟨fun eq => Subtype.ext eq,
      fun eq => congrArg (fun w : LinearMap.ker (ontoSyz T X n) => w.val) eq⟩
  exact h.trans (d_exact_ontoSyz T X (n+1) x)

theorem free_terms (X : FiniteMod T) (n : ℕ) :
    Module.Free T (freeTerm T X n) :=
  Module.Free.of_basis (Pi.basisFun T (Fin (cover T (syzygy T X n)).rank))

theorem flat_terms (X : FiniteMod T) (n : ℕ) :
    Module.Flat T (freeTerm T X n) := by
  letI := free_terms T X n
  infer_instance

abbrev torGroup (X Y : FiniteMod T) (n : ℕ) :=
  CompletedBarAugmentedCone.H
    (C := fun j => freeTerm T X j ⊗[T] Y.carrier)
    (d := fun j => (d T X j).rTensor Y.carrier) n

/-- Noetherianity is sufficient for the ordinary homology of a finite
chain term to be finite. Prove this over a symbolic complex first, so
the quotient's typeclass proof never unfolds the recursive syzygies. -/
private theorem finiteHomologyOfFiniteTerm
    (C : ℕ → Type u) [∀ n, AddCommGroup (C n)] [∀ n, Module T (C n)]
    (dd : ∀ n, C (n+1) →ₗ[T] C n) (n : ℕ)
    [Module.Finite T (C n)] :
    Module.Finite T (CompletedBarAugmentedCone.H (C := C) (d := dd) n) := by
  haveI : Module.Finite T (CompletedBarAugmentedCone.cycles (C := C) (d := dd) n) :=
    Module.Finite.of_injective
      (CompletedBarAugmentedCone.cycles (C := C) (d := dd) n).subtype
      (CompletedBarAugmentedCone.cycles (C := C) (d := dd) n).subtype_injective
  exact Module.Finite.quotient T (CompletedBarAugmentedCone.bd (C := C) (d := dd) n)

set_option maxHeartbeats 1400000 in
theorem finiteTorGroup (X Y : FiniteMod T) (n : ℕ) :
    Module.Finite T (torGroup T X Y n) := by
  let C := fun j => freeTerm T X j ⊗[T] Y.carrier
  let dd := fun j => (d T X j).rTensor Y.carrier
  haveI : Module.Finite T (C n) := by
    dsimp [C]
    infer_instance
  exact finiteHomologyOfFiniteTerm T C dd n

section Columns
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Algebra T Λ]
variable (X : IdempotentWords k Λ)

def leftColumn : Submodule T Λ where
  carrier := {x | x * X.e = x}
  zero_mem' := zero_mul _
  add_mem' := by
    intro x y hx hy
    exact (add_mul x y X.e).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' := by
    intro r x hx
    exact (smul_mul_assoc r x X.e).trans (congrArg (r • ·) hx)

def rightColumn : Submodule T Λ where
  carrier := {x | X.e * x = x}
  zero_mem' := mul_zero _
  add_mem' := by
    intro x y hx hy
    exact (mul_add X.e x y).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' := by
    intro r x hx
    change X.e * (r • x) = r • x
    rw [mul_smul_comm]
    exact congrArg (r • ·) hx

def finiteLeft [Module.Finite T Λ] : FiniteMod T where
  carrier := leftColumn T X
  add := inferInstance
  mod := inferInstance
  finite := Module.Finite.of_injective
    (leftColumn T X).subtype (leftColumn T X).subtype_injective

def finiteRight [Module.Finite T Λ] : FiniteMod T where
  carrier := rightColumn T X
  add := inferInstance
  mod := inferInstance
  finite := Module.Finite.of_injective
    (rightColumn T X).subtype (rightColumn T X).subtype_injective

omit [IsNoetherianRing T] in
/-- The original central scalar on the free corner acts just as its
right multiplication on the actual left column, not a new module. -/
theorem left_scalar_is_corner (r : T) (x : leftColumn T X) :
    (r • x : leftColumn T X).val = x.val * (algebraMap T Λ r * X.e) := by
  change r • x.val = x.val * (algebraMap T Λ r * X.e)
  calc
    _ = (algebraMap T Λ r * x.val) * X.e := by
      rw [mul_assoc, x.property, Algebra.smul_def]
    _ = (x.val * algebraMap T Λ r) * X.e :=
      congrArg (fun z => z * X.e) (Algebra.commutes r x.val)
    _ = _ := mul_assoc _ _ _

/-- The exact original corner map; its bijectivity specializes to the
free regular summand in an original NCCR. -/
def scalarCorner (r : T) : X.C :=
  ⟨algebraMap T Λ r * X.e, by
    constructor
    · change (algebraMap T Λ r * X.e) * X.e = algebraMap T Λ r * X.e
      rw [mul_assoc, X.he]
    · change X.e * (algebraMap T Λ r * X.e) = algebraMap T Λ r * X.e
      calc
        _ = (X.e * algebraMap T Λ r) * X.e := (mul_assoc _ _ _).symm
        _ = (algebraMap T Λ r * X.e) * X.e :=
          congrArg (fun z => z * X.e) (Algebra.commutes r X.e).symm
        _ = _ := by rw [mul_assoc, X.he]⟩

end Columns

-- Actual original free corner: use the given splitting already present in
-- migration.../HigherReconstruction/PeifferCorner.lean, not a caller's corner iso.
section ActualCorner
variable {k G : Type u} [Field k] [Algebra k T] [AddCommGroup G]
    [Module T G] [Module k G] [IsScalarTower k T G]
variable (D : FiniteQuotient.Corner T G)

omit [IsNoetherianRing T] in
theorem scalarCorner_bijective_of_actual_split :
    Function.Bijective (scalarCorner T (D.data k).words) := by
  constructor
  · intro a b e
    have read (r : T) :
        D.p ((scalarCorner T (D.data k).words r).val (D.j 1)) = r := by
      change D.p ((algebraMap T (Module.End T G) r) (D.e (D.j 1))) = r
      rw [Module.algebraMap_end_apply, D.e_apply, D.split, map_smul, D.split, smul_eq_mul, mul_one]
    exact (read a).symm.trans ((congrArg
      (fun x : (D.data k).words.C => D.p (x.val (D.j 1))) e).trans (read b))
  · intro x
    let r := D.p (x.val (D.j 1))
    refine ⟨r, Subtype.ext ?_⟩
    apply LinearMap.ext
    intro g
    change (algebraMap T (Module.End T G) r) (D.e g) = x.val g
    rw [Module.algebraMap_end_apply, D.e_apply]
    have right : x.val (D.j (D.p g)) = x.val g :=
      DFunLike.congr_fun x.property.1 g
    have left : D.j r = x.val (D.j 1) :=
      DFunLike.congr_fun x.property.2 (D.j 1)
    have jreal (t : T) : D.j t = t • D.j 1 := by
      simpa only [smul_eq_mul,mul_one] using D.j.map_smul t (1:T)
    calc
      _ = r • (D.p g • D.j 1) := congrArg (r • ·) (jreal (D.p g))
      _ = D.p g • (r • D.j 1) := by rw [smul_smul,smul_smul,mul_comm]
      _ = D.p g • x.val (D.j 1) := by rw [← jreal, left]
      _ = x.val (D.p g • D.j 1) := (x.val.map_smul _ _).symm
      _ = x.val (D.j (D.p g)) := congrArg x.val (jreal (D.p g)).symm
      _ = _ := right
end ActualCorner
#print axioms scalarCorner_bijective_of_actual_split

section Literal
open HHPrimitive HHBarMap HHBarMap.DGSide
open PeifferBar.Adjoined
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Algebra T Λ]
    [Module.Finite T Λ]
variable (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
variable (h : HHSemi.Presents (presentation W))

/-- Published Booth 3.2.2–3.2.4 on the literal quotient, specialized
to the original regular free corner (S=eΛe=T).
The complex here is computed from actual Λe and eΛ by the all-degree
free resolution constructed above. The compatibility records the
left structural T-action furnished by the bimodule triangle, not
a bare vector-space equivalence. The assignment j=-n-2 gives
Tor_{n+1}; Tor_0 is NOT H^-1. -/
structure Booth324OriginalComparison : Prop where
  corner : Function.Bijective (scalarCorner T W.words)
  tor_compare : ∀ n : ℕ, let j : ℤ := -(n : ℤ) - 2
    letI := h.leftModule j
    ∃ e : torGroup T (finiteLeft T W.words) (finiteRight T W.words) (n+1)
        ≃+ HHSemi.Cohom (presentation W) j,
      ∀ (r : T) x, e (r • x) = W.words.fragment.q (algebraMap T Λ r) • e x

theorem finiteBelowMinusOne
    (booth324 : Booth324OriginalComparison T W h) (n : ℕ) :
    Module.Finite W.words.fragment.H0 (h.Graded (-(n : ℤ)-2)) := by
  letI := h.leftModule (-(n : ℤ)-2)
  letI := finiteTorGroup T (finiteLeft T W.words) (finiteRight T W.words) (n+1)
  obtain ⟨e,he⟩ := booth324.tor_compare n
  exact ResidueDual.finite_of_cover
    (W.words.fragment.q.toRingHom.comp (algebraMap T Λ))
    e.toAddMonoidHom e.surjective he

/-- Use the existing internal original minus-one coefficient theorem
for -1; no periodicity and no actual Booth singularity comparison
are needed for this all-negative finiteness gate. -/
theorem finiteAllNegative
    (booth324 : Booth324OriginalComparison T W h)
    (minus : Module.Finite W.words.fragment.H0 (h.Graded (-1)))
    (j : ℤ) (hj : j < 0) : Module.Finite W.words.fragment.H0 (h.Graded j) := by
  by_cases he : j = -1
  · subst j
    exact minus
  · let n := (-j-2).toNat
    have hjn : j = -(n : ℤ)-2 := by dsimp [n]; omega
    rw [hjn]
    exact finiteBelowMinusOne T W h booth324 n

end Literal
#print axioms exactResolution
#print axioms finiteTorGroup
#print axioms finiteBelowMinusOne
#print axioms finiteAllNegative
end HigherReconstruction.OriginalFiniteTorPC
