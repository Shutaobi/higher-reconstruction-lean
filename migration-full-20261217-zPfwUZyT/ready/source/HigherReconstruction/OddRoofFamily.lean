import HigherReconstruction.OddRoofColumn

/-! The unrestricted Hom over a free family of exterior resolution
generators. No finite support is imposed across different generators,
only within a single value of the Laurent algebra. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 600000

namespace Column

omit [Fintype I] in
theorem theta_twist (i : I) (x : Exterior k I) :
    theta k i * x = KoszulWick.sign x * theta k i := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact (Algebra.commutes r (theta k i)).symm
  | add a b ha hb => rw [mul_add,ha,hb,map_add,add_mul]
  | ι_mul x v ih =>
    rw [← mul_assoc,theta]
    have e := ExteriorAlgebra.ι_add_mul_swap (R:=FormalDiagonalHessian.Periodic k)
      (Pi.single i 1 : I → FormalDiagonalHessian.Periodic k) v
    rw [eq_neg_of_add_eq_zero_left e,neg_mul,mul_assoc]
    rw [theta] at ih
    rw [ih,map_mul,CliffordAlgebra.involute_ι,neg_mul,neg_mul,mul_assoc]

theorem even_theta_zero (i : I) {n : ℤ} {x : Exterior k I}
    (h : x ∈ piece k I n) :
    theta k i * x - koszulSign k n • (x * theta k i) = 0 := by
  rw [theta_twist,internal_sign h,smul_mul_assoc,sub_self]

theorem odd_theta_zero (i : I) {n : ℤ} {x : Clifford k I}
    (h : x ∈ grade k I n) :
    base (theta k i) * x - koszulSign k n • (x * base (theta k i)) = 0 := by
  apply sub_eq_zero.mpr
  apply Clifford.ext
  · simp [fst_mul,theta_twist,internal_sign h.1]
  · have t : KoszulWick.sign (theta k i) = - theta k i := by
      rw [theta,CliffordAlgebra.involute_ι]
    have s : koszulSign k (n-1) = -koszulSign k n := by
      rw [neg_sign,show n+1=n-1+2*1 by omega,sign_even]
    simp [snd_mul,theta_twist,internal_sign h.2,t,s]

omit [Fintype I] [DecidableEq I] in
theorem even_period_zero (x : Exterior k I) :
    (period k 1 • (1 : Exterior k I)) * x - x * (period k 1 • (1 : Exterior k I)) = 0 := by
  rw [smul_mul_assoc,mul_smul_comm,mul_one,one_mul,sub_self]

/-- A joint degree class in both gradings of E₀ and E₁ respectively. -/
def E (m : ℤ) (a : ℕ) (x : Exterior k I) := x ∈ piece k I m ∧ x ∈ exactX k I a
def A (m : ℤ) (a : ℕ) (x : Clifford k I) := x ∈ grade k I m ∧ x ∈ exactC k I a

variable [CharZero k] {n : ℤ} {a : ℕ}
omit [CharZero k] in
theorem E.lift {x : Exterior k I} (h : E n a x) : A n a (liftL x) :=
  ⟨⟨h.1,Submodule.zero_mem _⟩, ⟨h.2,Submodule.zero_mem _⟩⟩

omit [CharZero k] in
theorem A.fst {x : Clifford k I} (h : A n a x) : E n a (first x) :=
  ⟨h.1.1,h.2.1⟩

theorem A.restrict {x : Clifford k I} (h : A (n+1) a x) : E (n+2) a (edge x) := by
  have g := shift_piece 1 h.1.2
  rw [show 2*1+(n+1-1)=n+2 by omega] at g
  exact ⟨Submodule.smul_mem _ (2:k) g,Submodule.smul_mem _ (2:k) (over _ h.2.2)⟩

theorem E.inverse {x : Exterior k I} (h : E (n+2) a x) : A (n+1) a (liftEdge x) := by
  have g := shift_piece (-1) h.1
  rw [show 2*(-1)+(n+2)=n+1-1 by omega] at g
  exact ⟨⟨Submodule.zero_mem _,Submodule.smul_mem _ (2:k)⁻¹ g⟩,
    ⟨Submodule.zero_mem _,Submodule.smul_mem _ (2:k)⁻¹ (over _ h.2)⟩⟩

omit [CharZero k] in
theorem A.smul {x : Clifford k I} (h : A n a x) (c : k) : A n a (c • x) :=
  ⟨Submodule.smul_mem _ c h.1,Submodule.smul_mem _ c h.2⟩

theorem A.differential {x : Clifford k I} (h : A n a x) (r : ℤ) : A (n+1) a (diff r x) := by
  have t : A (n-1+1) a x := by rwa [sub_add_cancel]
  have g := t.restrict.lift.smul (koszulSign k (r+1))
  rw [show n-1+2=n+1 by omega] at g
  exact g

theorem A.homotopy_mem {x : Clifford k I} (h : A (n+1) a x) (r : ℤ) : A n a (homotopy r x) := by
  have t : E (n-1+2) a (first x) := by rw [show n-1+2=n+1 by omega]; exact h.fst
  have g := t.inverse.smul (koszulSign k (r+1))
  rw [sub_add_cancel] at g
  exact g

variable {J : Type*}

abbrev Large (k I J : Type*) [Field k] := J → Clifford k I × Clifford k I
abbrev Small (k I J : Type*) [Field k] := J → Exterior k I × Exterior k I

def differential (r : J → ℤ) : Module.End k (Large k I J) where
  toFun x j := (0, diff (r j) (x j).1)
  map_add' x y := by funext j; simp
  map_smul' c x := by funext j; simp

def H (r : J → ℤ) : Module.End k (Large k I J) where
  toFun x j := (homotopy (r j) (x j).2,0)
  map_add' x y := by funext j; simp
  map_smul' c x := by funext j; simp

def project : Large k I J →ₗ[k] Small k I J where
  toFun x j := (first (x j).1,edge (x j).2)
  map_add' x y := by funext j; simp
  map_smul' c x := by funext j; simp

def includeEven : Small k I J →ₗ[k] Large k I J where
  toFun y j := (liftL (y j).1,liftEdge (y j).2)
  map_add' x y := by funext j; simp
  map_smul' c x := by funext j; simp

def Invariant (x : Large k I J) :=
  ∀ j, sigma (x j).1 = (x j).1 ∧ -sigma (x j).2 = (x j).2

theorem projection_fixed (x : Large k I J) : includeEven (project x) = x ↔ Invariant x := by
  rw [funext_iff]
  exact forall_congr' fun j => Prod.ext_iff.trans (and_congr (proj_zero _) (proj_one _))

theorem left_inverse (y : Small k I J) : project (includeEven y) = y :=
  funext fun j => Prod.ext rfl (edge_lift (y j).2)

theorem fixed_equiv : Function.Bijective (fun x : {x : Large k I J // Invariant x} =>
    project x.val) := by
  constructor
  · intro x y e
    exact Subtype.ext (((projection_fixed x.val).mpr x.property).symm.trans
      ((congrArg includeEven e).trans ((projection_fixed y.val).mpr y.property)))
  · intro y
    have t : Invariant (includeEven y) := (projection_fixed _).mp (congrArg includeEven (left_inverse y))
    exact ⟨⟨_,t⟩,left_inverse y⟩

omit [CharZero k] in
theorem differential_square (r : J → ℤ) (x : Large k I J) :
    differential r (differential r x) = 0 := by
  funext j; exact Prod.ext rfl (map_zero (diff (r j)))

omit [CharZero k] in
theorem project_d (r : J → ℤ) (x : Large k I J) :
    project (differential r x) = 0 :=
  funext fun j => Prod.ext rfl (edge_diff (r j) _)

omit [CharZero k] in
theorem d_include (r : J → ℤ) (y : Small k I J) :
    differential r (includeEven y) = 0 :=
  funext fun j => Prod.ext rfl (diff_base (r j) _)

theorem contraction (r : J → ℤ) (x : Large k I J) :
    H r (differential r x) + differential r (H r x) + includeEven (project x) = x := by
  funext j
  apply Prod.ext
  · change homotopy (r j) (diff (r j) (x j).1) + 0 + liftL (first (x j).1) = (x j).1
    rw [add_zero,homotopy_diff]
  · change 0 + diff (r j) (homotopy (r j) (x j).2) + liftEdge (edge (x j).2) = (x j).2
    rw [zero_add,diff_homotopy]

theorem exact_iff (r : J → ℤ) {x : Large k I J} (hx : differential r x = 0) :
    (∃ z, differential r z = x) ↔ project x = 0 := by
  constructor
  · rintro ⟨z,rfl⟩; exact project_d _ _
  · intro h
    have t := contraction r x
    rw [hx,map_zero,zero_add,h,map_zero,add_zero] at t
    exact ⟨H r x,t⟩

#print axioms even_theta_zero
#print axioms odd_theta_zero
#print axioms A.restrict
#print axioms E.inverse
#print axioms A.differential
#print axioms A.homotopy_mem
#print axioms fixed_equiv
#print axioms contraction
#print axioms exact_iff
end Column
end HigherReconstruction.OddRoof
