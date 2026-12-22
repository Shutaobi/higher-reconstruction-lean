import HigherReconstruction.D5GeoFoldMap
import HigherReconstruction.PeifferARDuality
import HigherReconstruction.PeifferCechQuotient

/-! §5.2 applied to the actual mixed multiplication on a folded algebra. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
universe u
variable {K R S W W' : Type u} [Field K]
    [Ring R] [Algebra K R] [Ring S] [Algebra K S]
    [Ring W] [Algebra K W] [Ring W'] [Algebra K W']
    {X : Fold K R W} {Y : Fold K S W'} {φ : R ≃ₐ[K] S}

namespace Fold
variable (X)

def actions : FixedPhi.Actions K K R X.B where
  L := LinearMap.mk₂ K X.L
    (fun a a' b => Subtype.ext <| show X.i (a+a') * b.val = X.i a * b.val + X.i a' * b.val by
      rw [map_add,add_mul])
    (fun c a b => Subtype.ext <| show X.i (c • a) * b.val = c • (X.i a * b.val) by
      rw [map_smul,smul_mul_assoc])
    (fun a b b' => Subtype.ext <| mul_add (X.i a) b.val b'.val)
    (fun c a b => Subtype.ext <| mul_smul_comm c (X.i a) b.val)
  R := LinearMap.mk₂ K (fun b a => X.D a b)
    (fun b b' a => Subtype.ext <| add_mul b.val b'.val (X.i a))
    (fun c b a => Subtype.ext <| smul_mul_assoc c b.val (X.i a))
    (fun b a a' => Subtype.ext <| show b.val * X.i (a+a') = b.val * X.i a + b.val * X.i a' by
      rw [map_add,mul_add])
    (fun c b a => Subtype.ext <| show b.val * X.i (c • a) = c • (b.val * X.i a) by
      rw [map_smul,mul_smul_comm])
  L_one b := Subtype.ext <| show X.i 1 * b.val = b.val by rw [map_one,one_mul]
  R_one b := Subtype.ext <| show b.val * X.i 1 = b.val by rw [map_one,mul_one]
  L_mul a c b := Subtype.ext <|
    show X.i (a*c)*b.val = X.i a*(X.i c*b.val) by rw [map_mul,mul_assoc]
  R_mul b a c := Subtype.ext <|
    show b.val*X.i (a*c) = b.val*X.i a*X.i c by rw [map_mul,mul_assoc]
  LR a b c := Subtype.ext <| (mul_assoc (X.i a) b.val (X.i c)).symm
  L_c c a b := Subtype.ext <| mul_smul_comm c (X.i a) b.val
  R_c c b a := Subtype.ext <| smul_mul_assoc c b.val (X.i a)

theorem action_L (a : R) (b : X.B) : X.actions.left a b = X.L a b := rfl
theorem action_D (a : R) (b : X.B) : X.actions.right b a = X.D a b := rfl

end Fold

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
