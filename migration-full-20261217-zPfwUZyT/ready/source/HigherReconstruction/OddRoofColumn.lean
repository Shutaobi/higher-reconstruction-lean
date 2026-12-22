import HigherReconstruction.OddRoofAction

/-! The mixed Hom generator ℓ has internal degree s, resolution length r.
Moving q past ℓ and then past a Hom of internal degree δ gives a sign
(-1)^(s+δ); the tensor differential contributes the additional (-1)^r.
In the exterior resolution s=r. No hypothesis of exterior-degree zero. -/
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

def first : Clifford k I →ₗ[k] Exterior k I where
  toFun := Clifford.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def second : Clifford k I →ₗ[k] Exterior k I where
  toFun := Clifford.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Multiplication by 2u and its inverse on actual finite Laurent values. -/
def forward : Module.End k (Exterior k I) where
  toFun x := (2:k) • (period k 1 • x)
  map_add' _ _ := by rw [smul_add,smul_add]
  map_smul' c x := by rw [smul_comm (period k 1) c,smul_comm (2:k) c]; rfl

def back : Module.End k (Exterior k I) where
  toFun x := (2:k)⁻¹ • (period k (-1) • x)
  map_add' _ _ := by rw [smul_add,smul_add]
  map_smul' c x := by rw [smul_comm (period k (-1)) c,smul_comm (2:k)⁻¹ c]; rfl

omit [Fintype I] [DecidableEq I] in
@[simp] theorem forward_back [CharZero k] (x : Exterior k I) : forward (back x) = x := by
  change (2:k) • (period k 1 • ((2:k)⁻¹ • (period k (-1) • x))) = x
  rw [smul_comm (period k 1) (2:k)⁻¹, smul_inv_smul₀ (by norm_num : (2:k) ≠ 0),
    smul_smul, periods,show period k (1 + -1) = 1 from rfl,one_smul]

omit [Fintype I] [DecidableEq I] in
@[simp] theorem back_forward [CharZero k] (x : Exterior k I) : back (forward x) = x := by
  change (2:k)⁻¹ • (period k (-1) • ((2:k) • (period k 1 • x))) = x
  rw [smul_comm (period k (-1)) (2:k), inv_smul_smul₀ (by norm_num : (2:k) ≠ 0),
    smul_smul, periods,show period k (-1 + 1) = 1 from rfl,one_smul]

/-- The actual signed left minus right action on a Hom value of degree m. -/
def action (m : ℤ) (x : Clifford k I) :=
  Q k I * x - koszulSign k m • (x * Q k I)

theorem edge_value (x : Clifford k I) : (x - sigma x) * Q k I = base (forward x.snd) := by
  have e : x - sigma x = pair 0 (x.snd + x.snd) := by
    apply Clifford.ext
    · change x.fst - x.fst = 0
      exact sub_self _
    · change x.snd - -x.snd = _
      rw [sub_neg_eq_add]; rfl
  rw [e]
  change _ = base ((2:k) • (period k 1 • x.snd))
  apply Clifford.ext <;> simp [Q,fst_mul,snd_mul,two_smul,smul_add]

theorem signed_action {m : ℤ} {x : Clifford k I} (h : x ∈ grade k I m) :
    koszulSign k m • action m x = -base (forward x.snd) := by
  rw [action,transport h,smul_sub,sign_smul_involutive,sign_smul_involutive,
    ← edge_value,sub_mul,neg_sub]

/-- Length-zero to length-one cochain differential after tensoring with
an exterior generator of resolution length r. -/
def diff (r : ℤ) : Module.End k (Clifford k I) :=
  koszulSign k (r+1) • (liftL.comp (forward.comp second))

/-- The degree-one Hom restriction, landing in E₀, not just its scalar
factor. The two powers of q have combined to u=q². -/
def edge : Clifford k I →ₗ[k] Exterior k I := forward.comp second

def liftEdge : Exterior k I →ₗ[k] Clifford k I := liftR.comp back

/-- A genuine homotopy on the length-one column, zero on the odd part. -/
def homotopy (r : ℤ) : Module.End k (Clifford k I) :=
  koszulSign k (r+1) • (liftEdge.comp first)

theorem diff_at (r : ℤ) (x : Clifford k I) :
    diff r x = koszulSign k (r+1) • base (forward x.snd) := rfl

theorem homotopy_at (r : ℤ) (x : Clifford k I) :
    homotopy r x = koszulSign k (r+1) • pair 0 (back x.fst) := rfl

theorem diff_identification (r s δ : ℤ) {x : Clifford k I} (h : x ∈ grade k I (s+δ)) :
    koszulSign k r • (koszulSign k (s+δ) • action (s+δ) x) = diff r x := by
  rw [signed_action h,smul_neg,diff_at,← neg_sign,neg_smul]

theorem edge_identification (s δ : ℤ) {x : Clifford k I}
    (h : x ∈ grade k I (s+δ+1)) :
    koszulSign k (s+δ) • action (s+δ+1) x = base (edge x) := by
  have t := signed_action h
  rw [← neg_sign,neg_smul,neg_inj] at t
  exact t

theorem homotopy_diff [CharZero k] (r : ℤ) (x : Clifford k I) :
    homotopy r (diff r x) + liftL (first x) = x := by
  rw [diff_at,map_smul,homotopy_at,sign_smul_involutive,fst_base,back_forward]
  rw [add_comm]
  exact add_components _

theorem diff_homotopy [CharZero k] (r : ℤ) (x : Clifford k I) :
    diff r (homotopy r x) + liftEdge (edge x) = x := by
  rw [homotopy_at,map_smul,diff_at,sign_smul_involutive,snd_pair,forward_back]
  change base x.fst + pair 0 (back (forward x.snd)) = x
  rw [back_forward]
  exact add_components _

theorem edge_lift [CharZero k] (y : Exterior k I) : edge (liftEdge y) = y :=
  forward_back _

theorem edge_diff (r : ℤ) (x : Clifford k I) : edge (diff r x) = 0 := by
  rw [diff_at,map_smul]
  change koszulSign k (r+1) • forward (0:Exterior k I) = 0
  rw [map_zero,smul_zero]

theorem diff_base (r : ℤ) (x : Exterior k I) : diff r (base x) = 0 := by
  rw [diff_at,snd_base,map_zero,map_zero,smul_zero]

theorem proj_zero [CharZero k] (x : Clifford k I) : liftL (first x) = x ↔ sigma x = x := by
  rw [sigma_fixed,eq_comm]
  rfl

theorem proj_one [CharZero k] (x : Clifford k I) : liftEdge (edge x) = x ↔ -sigma x = x := by
  change pair 0 (back (forward x.snd)) = x ↔ -sigma x = x
  rw [back_forward]
  constructor
  · intro h
    have g : x.fst=0 := congrArg Clifford.fst h.symm
    apply Clifford.ext
    · change -x.fst=x.fst
      rw [g,neg_zero]
    · exact neg_neg _
  · intro h
    have g : -x.fst = x.fst := congrArg Clifford.fst h
    exact Clifford.ext ((neg_eq_self k _).mp g).symm rfl

theorem diff_anti [CharZero k] (r : ℤ) {x : Clifford k I} (h : sigma x = -x) :
    homotopy r (diff r x) = x := by
  have e : x.fst = -x.fst := congrArg Clifford.fst h
  have f : first x = 0 := (neg_eq_self k _).mp e.symm
  have t := homotopy_diff r x
  rwa [f,map_zero,add_zero] at t

theorem homotopy_anti [CharZero k] (r : ℤ) {x : Clifford k I} (h : sigma x = x) :
    diff r (homotopy r x) = x := by
  have t := diff_homotopy r x
  rw [(sigma_fixed _).mp h] at t ⊢
  have z : edge (base x.fst) = 0 := map_zero forward
  rwa [z,map_zero,add_zero] at t

#print axioms diff_identification
#print axioms edge_identification
#print axioms homotopy_diff
#print axioms diff_homotopy
#print axioms proj_one
#print axioms edge_lift
#print axioms diff_anti
#print axioms homotopy_anti
end Column
end HigherReconstruction.OddRoof
