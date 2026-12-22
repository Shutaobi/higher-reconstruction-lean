import HigherReconstruction.DiagonalSignedRead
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

theorem Reads.front (u : Walk B x y) (h : u.deg+(p+1)+1=n) :
    N.encode n (Walk.front f u h) =
      koszulSign k (p+1) • conv D ((θ g (p+1)).comp corestrict) F (spell N u) := by
  cases u with
  | nil =>
    rw [Walk.front_nil,map_zero,spell_nil,conv_one,LinearMap.comp_apply,
      core_one,map_zero,map_zero,LinearMap.zero_apply,smul_zero]
  | @cons m z q a v =>
    rw [Walk.front_cons,twist_as_sign (k:=k),map_smul,spell_cons,conv_first]
    change koszulSign k ((p+1)*(q-1)) • N.encode n (U.m _ a (f v rfl)) = _
    rw [N.mul,j _ _,theta_grade _ (N.grade a),map_smul,LinearMap.smul_apply,
      smul_smul,← koszulSign_add,show (p+1)+(p+1)*(q-1+1) =
        ((p+1)+(p+1))+(p+1)*(q-1) by ring,koszulSign_add ((p+1)+(p+1)),
      koszulSign_add (p+1) (p+1),sign_square,one_mul]

theorem Reads.final (v : Walk B y z) (a : U.c.X q)
    (h : v.deg+(q-1+0)+(p+1)+1=n) :
    N.encode n (Walk.finalFace f v (x:=x) a h) =
      -conv D ((θ g 1).comp F) corestrict (spell N v * letter (N.encode q a)) := by
  rw [Walk.finalFace,map_neg,twist_as_sign (k:=k),map_smul,conv_last,LinearMap.comp_apply]
  have g₀ := N.grade (f v rfl)
  rw [j _ _] at g₀
  change -(koszulSign k (v.deg+(p+1)) • N.encode n (U.m _ (f v rfl) a)) = _
  rw [N.mul,j _ _,theta_grade _ g₀,sub_add_cancel,one_mul,map_smul,LinearMap.smul_apply]

#print axioms Reads.front
#print axioms Reads.final

end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
