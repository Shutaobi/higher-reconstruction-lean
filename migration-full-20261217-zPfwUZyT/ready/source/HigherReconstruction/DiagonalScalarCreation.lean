import HigherReconstruction.DiagonalScalarTarget
import HigherReconstruction.DiagonalPairData

/-!
# Creation operators on Hom(U,Δ) for the actual diagonal

The coordinates in the creation homotopies are now 1−s and zᵢ−yᵢ,
not z and y. The lifted hᵢ and potential terms cause no obstruction,
because their wedges anticommute with every creation operator.
-/
namespace HigherReconstruction.DiagonalScalar
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization CompletedDiagonalRegularity
open DiagonalWeights DiagonalRegularCAR DiagonalCurved DiagonalRect DiagonalExterior
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalRight DiagonalPhi DiagonalMixed DiagonalEnd
variable [CharZero k] (F : MvPowerSeries I (Periodic k))
    (U : Probe (Coeff k I) (period * put (difference F)))
variable [DecidableEq I]

abbrev inc (k : Type*) [Field k] (i : Option I) := wedge (R := S k I) (e (Coeff k I) i)
abbrev dec (k : Type*) [Field k] (i : Option I) := c (Coeff k I) i

omit [CharZero k] [Fintype I] in
theorem car (i j : Option I) (x : Ext (S k I) (V k I)) :
    dec k i (inc k j x) + inc k j (dec k i x) = if i = j then x else 0 := by
  have he := DFunLike.congr_fun
    (basicCAR (LinearMap.proj i : Module.Dual (S k I) (V k I)) (e (Coeff k I) j)) x
  rw [scalar_apply,LinearMap.proj_apply] at he
  refine he.trans ?_
  by_cases h : i = j
  · subst i; simp [e]
  · simp [e,h]

theorem d_inc (i : Option I) (x : Ext (S k I) (V k I)) :
    (diagonal F).D (inc k i x) + inc k i ((diagonal F).D x) = baseAxis (k := k) i • x := by
  have h := formal_delta_wedge F i
  rw [delta_apply,parity_wedge] at h
  have he := DFunLike.congr_fun h x
  rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,LinearMap.neg_apply,
    sub_neg_eq_add,scalar_apply,axis_actual,IsScalarTower.algebraMap_smul] at he
  exact he

def post (n m : ℤ) (f : Ops (S k I) (V k I))
    (hf : ∀ a x, x ∈ (diagonal F).part (a+n) → f x ∈ (diagonal F).part (a+m)) :
    (hom U.obj (diagonal F)).X n →ₗ[Coeff k I] (hom U.obj (diagonal F)).X m where
  toFun z := ⟨f.comp z.val, fun a x hx => hf a _ (z.property _ x hx)⟩
  map_add' y z := Subtype.ext (LinearMap.ext fun x => map_add f (y.val x) (z.val x))
  map_smul' a z := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change f (a • z.val x) = a • f (z.val x)
    rw [← IsScalarTower.algebraMap_smul (S k I) a,map_smul,IsScalarTower.algebraMap_smul]

def H (i : Option I) (n : ℤ) := post F U (n+1) n (inc k i) (by
  intro a x hx
  rw [show a+n=a+(n+1)+(-1) by omega]
  exact degree_on_vectors _ _ (wedge_wt _ (basis_zero _ i)) _ x hx)

def L (i : Option I) (n : ℤ) := post F U n (n+1) (dec k i) (by
  intro a x hx
  rw [← add_assoc]
  exact degree_on_vectors _ _ (c_wt i) _ x hx)

theorem d_H (i : Option I) (n : ℤ) (z : (hom U.obj (diagonal F)).X (n+1)) :
    (hom U.obj (diagonal F)).d n (H F U i n z) +
      H F U i (n+1) ((hom U.obj (diagonal F)).d (n+1) z) = baseAxis (k := k) i • z := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change ((hom U.obj (diagonal F)).d n (H F U i n z)).val x +
    inc k i (((hom U.obj (diagonal F)).d (n+1) z).val x) = baseAxis (k := k) i • z.val x
  rw [hom_apply,hom_apply]
  exact DiagonalPoint.cancel (diagonal F).D (inc k i) n (z.val x) (z.val (U.obj.D x)) _
    (d_inc F i (z.val x))

def system : Data (baseAxis (k := k) (I := I)) (hom U.obj (diagonal F)) where
  H := H F U
  L := L F U
  nil i _ z := Subtype.ext (LinearMap.ext fun x =>
    DFunLike.congr_fun (wedge_sq (R := S k I) (e (Coeff k I) i)) (z.val x))
  anti i j _ z := Subtype.ext (LinearMap.ext fun x => eq_neg_iff_add_eq_zero.mpr
    (DFunLike.congr_fun (wedge_anticommutes (R := S k I)
      (e (Coeff k I) i) (e (Coeff k I) j)) (z.val x)))
  cross i j h _ z := Subtype.ext (LinearMap.ext fun x =>
    eq_neg_iff_add_eq_zero.mpr ((car i j (z.val x)).trans (if_neg h)))
  split i _ z := Subtype.ext (LinearMap.ext fun x =>
    (car i i (z.val x)).trans (if_pos rfl))
  d := d_H F U

theorem system_apply (i : Option I) (n : ℤ)
    (z : (hom U.obj (diagonal F)).X (n+1)) (x : U.space) :
    ((system F U).H i n z).val x = inc k i (z.val x) := rfl

#print axioms d_inc
#print axioms d_H
#print axioms system
end
end HigherReconstruction.DiagonalScalar
