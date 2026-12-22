import HigherReconstruction.DiagonalSignedOuter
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


theorem prefix_tensor (F : Co k A) (v w : V k A) (a : L k A) (h : Grade g q a) :
    F (v * D.b (letter a * w)) =
      -F (v * (letter (D.d a) * w)) +
        koszulSign k q • F (v * left D a w) +
        koszulSign k q • F ((v * letter a) * D.b w) := by
  rw [b_first,theta_grade _ h,one_mul,←neg_sign,neg_smul,left_neg,left_smul,
    map_neg,map_smul,neg_mul,smul_mul_assoc,sub_neg_eq_add,sub_neg_eq_add,mul_add,
    mul_add,mul_neg,mul_smul_comm,mul_smul_comm,mul_assoc v (letter a),
    map_add,map_add,map_neg,map_smul,map_smul]

variable {N} {F : Co k A} {f : TermsAt (Table.single U) (p+1)}
    (j : Reads N f F)
include j

theorem Reads.inner (v : Walk B y z) (a : U.c.X q) (u : Walk B x m)
    (h : v.deg+(q-1+u.deg)+(p+1)+1=n) :
    N.encode n (Walk.inside f v a u h) =
      koszulSign k (v.deg+(p+1)) •
        (-F (spell N v * (letter (D.d (N.encode q a)) * spell N u))) := by
  rw [Walk.inside,map_neg,twist_as_sign (k:=k),map_smul,j.slot,smul_neg]
  change _ = -(koszulSign k _ • F (spell N v * (letter (D.d _) * spell N u)))
  rw [← N.d]
  rfl

theorem Reads.binary (v : Walk B y z) (a : U.c.X q) (b : U.c.X r) (u : Walk B x a₀)
    (h : v.deg+(q-1+(r-1+u.deg))+(p+1)+1=n) :
    N.encode n (Walk.collapse f (d:=m) v a b u h) =
      koszulSign k (v.deg+(p+1)) • (koszulSign k (q-1) •
        F (spell N v * left D (N.encode q a) (letter (N.encode r b)*spell N u))) := by
  rw [Walk.collapse,twist_as_sign (k:=k),map_smul,j.slot,left_apply,
    koszulSign_add (v.deg+(p+1)),mul_smul,← N.mul rfl]
  rfl

#print axioms prefix_tensor
#print axioms Reads.inner
#print axioms Reads.binary

end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
