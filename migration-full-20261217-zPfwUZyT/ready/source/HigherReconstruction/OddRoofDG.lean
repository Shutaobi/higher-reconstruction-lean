import HigherReconstruction.OddRoofStrict
import HigherReconstruction.OddRoofWeight
import HigherReconstruction.HHBarCharBiContract

/-! Instantiate the pre-existing RawDG on E₀ and E₁. All the bar identities
then come from associativity in the exterior algebra and its actual twisted
Clifford extension. No square-zero assumption is supplied on either bar. -/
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

namespace Taylor
open HigherReconstruction.Characteristic
open HigherReconstruction.Characteristic.Unfold
variable {T X : Type*} [Ring X] [Module k X]
  [IsScalarTower k X X] [SMulCommClass k X X]

def coordMul (B : Module.Basis T k X) :
    Letters k T →ₗ[k] Letters k T →ₗ[k] Letters k T :=
  LinearMap.mk₂ k (fun x y => B.repr (B.repr.symm x * B.repr.symm y))
    (by intro x y z; dsimp only; rw [map_add,add_mul,map_add])
    (by intro c x z; dsimp only; rw [map_smul,smul_mul_assoc,map_smul])
    (by intro x y z; dsimp only; rw [map_add,mul_add,map_add])
    (by intro c x z; dsimp only; rw [map_smul,mul_smul_comm,map_smul])

theorem coordMul_at (B : Module.Basis T k X) (x y : Letters k T) :
    coordMul B x y = B.repr (B.repr.symm x * B.repr.symm y) := rfl

theorem coordMul_basis (B : Module.Basis T k X) (x y : T) :
    coordMul B (Finsupp.single x 1) (Finsupp.single y 1) = B.repr (B x * B y) := by
  rw [coordMul_at,unrepr,unrepr,one_smul,one_smul]

def dg (B : Module.Basis T k X) (g : T → ℤ)
    (mul : ∀ i j a, a ∈ (B.repr (B i * B j)).support → g a = g i + g j + 1) : RawDG k g where
  d := 0
  mul := coordMul B
  d_grade := by simp
  mul_grade i j a h := mul i j a (by rwa [coordMul_basis] at h)
  sq _ := rfl
  assoc x y z := by
    rw [coordMul_at,coordMul_at,coordMul_at,coordMul_at,LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply,mul_assoc]
  leibniz := by simp

theorem dg_units (B : Module.Basis T k X) (g : T → ℤ)
    (m : ∀ i j a, a ∈ (B.repr (B i * B j)).support → g a = g i + g j + 1)
    (u : T) (hu : B u = 1) (x : Letters k T) :
    (dg B g m).mul (Finsupp.single u 1) x = x ∧ (dg B g m).mul x (Finsupp.single u 1) = x := by
  change coordMul B _ x = _ ∧ coordMul B x _ = _
  rw [coordMul_at,coordMul_at,unrepr,hu,one_smul,one_mul,mul_one,LinearEquiv.apply_symm_apply]
  exact ⟨rfl,rfl⟩

variable [CharZero k] (P : Palette k I)

def dg₀ : RawDG k (wt false P.g) :=
  dg P.basic (wt false P.g) (by
    intro i j z h
    have e := P.evenFrame.support
      (piece_mul (P.evenFrame.degree i) (P.evenFrame.degree j)) z h
    change wt false P.g z + 1 = (wt false P.g i + 1) + (wt false P.g j + 1) at e
    omega)

def dg₁ : RawDG k (wt true P.g) :=
  dg P.odd (wt true P.g) (by
    intro i j z h
    have e := P.oddFrame.support
      (Clifford.grade_mul (P.odd_degree i) (P.odd_degree j)) z h
    change wt true P.g z + 1 = (wt true P.g i + 1) + (wt true P.g j + 1) at e
    omega)

theorem dg₀_m : (dg₀ P).m = mu₀ P := by
  funext w
  match w with
  | [] | _::_::_::_ => rfl
  | [a] => change -(0 : Letters k _) = 0; exact neg_zero
  | [a,b] => exact congrArg (koszulSign k (wt false P.g a) • ·) (coordMul_basis P.basic a b)

theorem dg₁_m : (dg₁ P).m = mu₁ P := by
  funext w
  match w with
  | [] | _::_::_::_ => rfl
  | [a] => change -(0 : Letters k _) = 0; exact neg_zero
  | [a,b] => exact congrArg (koszulSign k (wt true P.g a) • ·) (coordMul_basis P.odd a b)

theorem dg₀_units (x : Letters k (P.S × ℤ)) :
    (dg₀ P).mul (Finsupp.single (P.u,0) 1) x = x ∧
    (dg₀ P).mul x (Finsupp.single (P.u,0) 1) = x := by
  unfold dg₀
  exact dg_units _ _ _ _ P.evenFrame.one x

theorem dg₁_units (x : Letters k (P.S × ℤ)) :
    (dg₁ P).mul (Finsupp.single (P.u,0) 1) x = x ∧
    (dg₁ P).mul x (Finsupp.single (P.u,0) 1) = x := by
  unfold dg₁
  exact dg_units _ _ _ _ P.oddFrame.one x

theorem d_grade (d : Bool) (u : P.S × ℤ) (h : u = (P.u,0)) : wt d P.g u = -1 := by
  rw [h,wt]
  exact (show P.g P.u + step d * 0 = -1 by rw [mul_zero,add_zero,P.unit_grade])

theorem restrict_grade {p : ℤ} {f : Co k (P.S × ℤ)}
    (hf : Fixed f) (gf : ArrayGraded (wt true P.g) p f) :
    ArrayGraded (wt false P.g) p (restrict P f) := by
  intro w a ha
  rw [Finsupp.mem_support_iff,restrict_coefficient P hf] at ha
  have e := gf _ _ (Finsupp.mem_support_iff.mpr ha)
  rw [doubled_degree] at e
  have d : degree (wt true P.g) (w.map twice) = degree (wt false P.g) w := by
    simp only [degree,List.map_map,Function.comp_def,doubled_degree]
  rwa [d] at e

theorem bar_square :
    (insertionBar (wt false P.g) (mu₀ P)).comp (insertionBar (wt false P.g) (mu₀ P)) = 0 ∧
    (insertionBar (wt true P.g) (mu₁ P)).comp (insertionBar (wt true P.g) (mu₁ P)) = 0 := by
  rw [← dg₀_m,← dg₁_m]
  exact ⟨(dg₀ P).square,(dg₁ P).square⟩

#print axioms dg₀_m
#print axioms dg₁_m
#print axioms dg₀_units
#print axioms dg₁_units
#print axioms restrict_grade
#print axioms bar_square
end Taylor
end HigherReconstruction.OddRoof
