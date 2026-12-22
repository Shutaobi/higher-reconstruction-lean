import HigherReconstruction.DiagonalCreationExact
import HigherReconstruction.DiagonalMixedCAR
import HigherReconstruction.DiagonalPairFrame

/-!
# The coordinate creation system on Hom(U,Y)

The contractions on the target Y are now used for *post*composition.
No sign is inserted into H here, in contrast to precomposition on ΦΔ.
-/

namespace HigherReconstruction.DiagonalPoint
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal DiagonalWeights DiagonalMixed DiagonalCurved
open DiagonalExterior DiagonalRect DiagonalResidue ExteriorFiniteBasis
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
    {F : MvPowerSeries I (Periodic k)} {b : I → MvPowerSeries I (Periodic k)}
    (hb : Splits F b)
variable [DecidableEq I]
    {M : Type (max u v)} [AddCommGroup M] [Module (S k I) M]
    [Module (Coeff k I) M] [IsScalarTower (Coeff k I) (S k I) M]
    (U : Object (Coeff k I) (S k I) M (period * put (difference F)))

theorem d_create (i : I ⊕ I) (x : End (Coeff k I) I) :
    (pair hb).D (create i x) + create i ((pair hb).D x) = (X i : Coeff k I) • x := by
  cases i with
  | inl i => exact (killZ hb i).eqn x
  | inr i => exact (killY hb i).eqn x

def post (n m : ℤ) (f : Module.End (S k I) (End (Coeff k I) I))
    (hf : ∀ a x, wt (a+n) x → wt (a+m) (f x)) :
    (hom U (pair hb)).X n →ₗ[Coeff k I] (hom U (pair hb)).X m where
  toFun z := ⟨f.comp z.val, fun a x hx => hf a _ (z.property _ x hx)⟩
  map_add' y z := Subtype.ext (LinearMap.ext fun x => map_add f (y.val x) (z.val x))
  map_smul' a z := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change f (a • z.val x) = a • f (z.val x)
    rw [← IsScalarTower.algebraMap_smul (S k I) a,map_smul,IsScalarTower.algebraMap_smul]

def H (i : I ⊕ I) (n : ℤ) := post hb U (n+1) n (create i) (by
  intro a f hf
  have h := create_wt i _ f hf
  rw [show a+(n+1)-1=a+n by omega] at h
  exact h)

def L (i : I ⊕ I) (n : ℤ) := post hb U n (n+1) (erase i) (by
  intro a f hf
  rw [← add_assoc]
  exact erase_wt i _ f hf)

theorem cancel {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    (D K : Module.End R N) (n : ℤ) (x y z : N)
    (h : D (K x) + K (D x) = z) :
    D (K x) - twist n (K y) + K (D x - twist (n+1) y) = z := by
  rw [map_sub,twist_map,twist_succ,← h]
  abel

set_option maxHeartbeats 450000 in
omit [IsScalarTower (Coeff k I) (S k I) M] in
theorem H_d (i : I ⊕ I) (n : ℤ) (z : (hom U (pair hb)).X (n+1)) :
    (hom U (pair hb)).d n (H hb U i n z) +
      H hb U i (n+1) ((hom U (pair hb)).d (n+1) z) = (X i : Coeff k I) • z := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change ((hom U (pair hb)).d n (H hb U i n z)).val x +
    create i (((hom U (pair hb)).d (n+1) z).val x) = (X i : Coeff k I) • z.val x
  rw [hom_apply,hom_apply]
  exact cancel (R := S k I) (N := End (Coeff k I) I) (pair hb).D (create (A := Coeff k I) i)
    n (z.val x) (z.val (U.D x)) _ (d_create hb i (z.val x))

def system : DiagonalCreation.Data (hom U (pair hb)) where
  H := H hb U
  L := L hb U
  nil i _ z := Subtype.ext (LinearMap.ext fun x => create_nil i (z.val x))
  anti i j _ z := Subtype.ext (LinearMap.ext fun x => create_anti i j (z.val x))
  cross i j h _ z := Subtype.ext (LinearMap.ext fun x =>
    eq_neg_iff_add_eq_zero.mpr ((erase_create i j (z.val x)).trans (if_neg h)))
  split i _ z := Subtype.ext (LinearMap.ext fun x =>
    (erase_create i i (z.val x)).trans (if_pos rfl))
  d := H_d hb U

#print axioms H_d
#print axioms system
end
end HigherReconstruction.DiagonalPoint
