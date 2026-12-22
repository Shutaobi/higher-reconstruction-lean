import HigherReconstruction.DiagonalTargetPoint

/-!
# Creation–annihilation identities on the target Hom into K′
-/
noncomputable section
namespace HigherReconstruction.PointRecovery
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes DiagonalTower DiagonalWeights
open DiagonalRight DiagonalCurved DiagonalRect
universe u v
variable {k : Type u} [Field k] {I : Type v} {B : Type} [Fintype B]
    {p : Periodic (R k I)} {n m r : ℤ}
    {U V L K : Probe (R k I) p}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 100000

open FormalDiagonalSubstitution CompletedDiagonalOperators CompletedDiagonalSpecialization
  CompletedDiagonalFormal DiagonalOrdinary DiagonalMixed DiagonalExterior ExteriorFiniteBasis
  DiagonalResidue DiagonalEnd
variable [Fintype I] {F : P k I} {b : I → P k I} (hb : Splits F b)
variable [DecidableEq I] (T : Probe (R k I) (curvature F))

abbrev inc (k : Type*) [Field k] (i : I) := wedge (R := Target k I) (e (P k I) i)
abbrev dec (k : Type*) [Field k] (i : I) := c (P k I) i

omit [Fintype I] in
theorem car (i j : I) (x : Space k I) :
    dec k i (inc k j x) + inc k j (dec k i x) = if i = j then x else 0 := by
  have he := DFunLike.congr_fun
    (basicCAR (LinearMap.proj i : Module.Dual (Target k I) (I → Target k I)) (e (P k I) j)) x
  rw [scalar_apply,LinearMap.proj_apply] at he
  refine he.trans ?_
  by_cases h : i = j
  · subst i; simp [e]
  · simp [e,h]

def kill (i : I) : Kills (point hb).obj (X i) where
  H := inc k i
  degree n x hx := by
    rw [sub_eq_add_neg]
    exact degree_on_vectors _ _ (wedge_wt _ (basis_zero _ i)) _ x hx
  eqn x := by
    have h : delta (D b) (wedge (e (P k I) i)) =
        scalar (algebraMap (R k I) (Target k I) (X i)) := by
      rw [DiagonalOrdinary.D,DiagonalMixed.e,delta_wedge,rowAll_basis]
      rfl
    rw [delta_apply,parity_wedge] at h
    refine (sub_neg_eq_add _ _).symm.trans ((DFunLike.congr_fun h x).trans ?_)
    exact IsScalarTower.algebraMap_smul (Target k I) (X i : R k I) (show Space k I from x)

def up (i : I) (n : ℤ) :
    (Maps T (point hb)).X (n+1) →ₗ[R k I] (Maps T (point hb)).X n :=
  (product (U:=T) (V:=point hb) (L:=point hb) (show (-1:ℤ)+(n+1)=n by omega)).flip
    ⟨(kill hb i).H,by
      intro a x hx
      rw [← sub_eq_add_neg]
      exact (kill hb i).degree _ _ hx⟩

def down (i : I) (n : ℤ) :
    (Maps T (point hb)).X n →ₗ[R k I] (Maps T (point hb)).X (n+1) :=
  (product (U:=T) (V:=point hb) (L:=point hb) (show 1+n=n+1 by omega)).flip
    ⟨dec k i,fun _ x hx => degree_on_vectors _ _ (c_wt i) _ x hx⟩

theorem d_up (i : I) (n : ℤ) (z : (Maps T (point hb)).X (n+1)) :
    (Maps T (point hb)).d n (up hb T i n z) +
    up hb T i (n+1) ((Maps T (point hb)).d (n+1) z) = (X i : R k I) • z := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change ((Maps T (point hb)).d n (up hb T i n z)).val x +
    (kill hb i).H (((Maps T (point hb)).d (n+1) z).val x) = (X i : R k I) • z.val x
  rw [hom_apply,hom_apply]
  exact DiagonalPoint.cancel (point hb).obj.D (kill hb i).H n (z.val x) (z.val (T.obj.D x)) _
    ((kill hb i).eqn (z.val x))

def creation : DiagonalCreation.Data (Maps T (point hb)) where
  H := up hb T
  L := down hb T
  nil i _ z := Subtype.ext (LinearMap.ext fun x =>
    DFunLike.congr_fun (wedge_sq (R := Target k I) (e (P k I) i)) (z.val x))
  anti i j _ z := Subtype.ext (LinearMap.ext fun x => eq_neg_iff_add_eq_zero.mpr
    (DFunLike.congr_fun (wedge_anticommutes (R := Target k I)
      (e (P k I) i) (e (P k I) j)) (z.val x)))
  cross i j h _ z := Subtype.ext (LinearMap.ext fun x =>
    eq_neg_iff_add_eq_zero.mpr ((car i j (z.val x)).trans (if_neg h)))
  split i _ z := Subtype.ext (LinearMap.ext fun x =>
    (car i i (z.val x)).trans (if_pos rfl))
  d := d_up hb T

#print axioms kill
#print axioms creation
end HigherReconstruction.PointRecovery
end
