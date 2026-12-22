import HigherReconstruction.DiagonalSignedInner
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights Ordered
open Table.Walk PointRecovery.Morita.Hoch
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ} {D : RawDG k g}
    {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
    {x y z m a₀ : Unit} {p q n r t : ℤ}
local notation "B" => (Table.single U)
set_option maxHeartbeats 550000
set_option maxRecDepth 4200


variable {N} {F : Co k A} {f : TermsAt (Table.single U) (p+1)}
    (j : Reads N f F)
include j

theorem Reads.scan_nonempty (v : Walk B y z) (a : U.c.X q) (u : Walk B x m)
    (h : v.deg+(q-1+u.deg)+(p+1)+1=n) :
    N.encode n (Walk.scan f v (.cons a u) h) =
      koszulSign k (v.deg+(p+1)) •
        F (spell N v * D.b (letter (N.encode q a) * spell N u)) -
      conv D ((θ g 1).comp F) corestrict
        (spell N v * (letter (N.encode q a) * spell N u)) := by
  induction u generalizing y q with
  | nil =>
    rw [Walk.scan_cons,map_add,map_add,j.inner,Walk.following_nil,j.final,
      Walk.scan_nil,map_zero,prefix_tensor _ _ _ _ (N.grade a),spell_nil,left_one,
      D.b_zero]
    simp only [mul_zero,map_zero,smul_zero,add_zero,mul_one,sub_eq_add_neg]
  | @cons i l r b u ih =>
    rw [Walk.scan_cons,map_add,map_add,j.inner,Walk.following_cons,j.binary,ih,
      Walk.deg_append,Walk.deg_cons,Walk.deg_nil,add_zero,
      spell_append,spell_cons,spell_cons,spell_nil,mul_one,
      prefix_tensor _ _ _ _ (N.grade a)]
    rw [show v.deg+(q-1)+(p+1)=v.deg+(p+1)+(q-1) by omega,
        koszulSign_add (v.deg+(p+1)),mul_smul,
        mul_assoc (spell N v) (letter (N.encode q a)) (letter (N.encode r b)*spell N u)]
    simp only [smul_add]
    abel

theorem Reads.scan (u : Walk B x y) (h : 0+u.deg+(p+1)+1=n) :
    N.encode n (Walk.scan f (.nil y) u h) =
      koszulSign k (p+1) • F (D.b (spell N u)) -
      conv D ((θ g 1).comp F) corestrict (spell N u) := by
  cases u with
  | nil =>
    rw [Walk.scan_nil,map_zero,spell_nil,D.b_zero,map_zero,smul_zero,conv_one,
      core_one,map_zero,sub_zero]
  | cons a u =>
    rw [j.scan_nonempty,Walk.deg_nil,zero_add,spell_nil,one_mul,one_mul,spell_cons]

#print axioms Reads.scan_nonempty
#print axioms Reads.scan

end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
