import HigherReconstruction.DiagonalBRTVActualKoszulGradedHomDiff31
import HigherReconstruction.DiagonalBRTVActualKoszulGradedHomComp31

/-! Genuine restriction from P to k, with actual bilinear native
composition in exactly the degree convention of the printed dg
table. No alternate Hom or selected representatives are used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh
open DiagonalTower (Cochain)
universe u
variable {k I : Type u} [Field k] {F : P k I}
set_option maxRecDepth 4700

private def actualCohsRestrictLinear31 {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    [Module (P k I) X] [Module (P k I) Y] (f : X →ₗ[P k I] Y) :
    letI : Module k X := Module.compHom X (algebraMap k (P k I))
    letI : Module k Y := Module.compHom Y (algebraMap k (P k I))
    X →ₗ[k] Y := by
  letI : Module k X := Module.compHom X (algebraMap k (P k I))
  letI : Module k Y := Module.compHom Y (algebraMap k (P k I))
  exact ⟨f.toAddMonoidHom,fun a x => f.map_smul (algebraMap k (P k I) a) x⟩

def actualCohsKLinearComplex31 (A B : KoszulBounded31 F) : Cochain.{u,u} k where
  X q := actualKoszulCohsHom31 A B q
  module q := Module.compHom (actualKoszulCohsHom31 A B q) (algebraMap k (P k I))
  d q := actualCohsRestrictLinear31 ((actualKoszulCohsHomComplex31 A B).d q)
  dd q x := (actualKoszulCohsHomComplex31 A B).dd q x

theorem actualCohsKLinear_d_read31 (A B : KoszulBounded31 F) (q : ℤ)
    (x : (actualCohsKLinearComplex31 A B).X q) :
    ((actualCohsKLinearComplex31 A B).d q x).val = delta q x.val := rfl

variable {A B C : KoszulBounded31 F}

def actualCohsTableCompCore31 {p q n : ℤ} (e : q+p=n)
    (x : (actualCohsKLinearComplex31 B C).X p) (y : (actualCohsKLinearComplex31 A B).X q) :
    (actualCohsKLinearComplex31 A C).X n := by
  cases e
  exact actualKoszulCohsComp31 x y

theorem actualCohsTableCompCore_read31 {p q n : ℤ} (e : q+p=n)
    (x : (actualCohsKLinearComplex31 B C).X p) (y : (actualCohsKLinearComplex31 A B).X q) :
    (actualCohsTableCompCore31 e x y).val = regrade e (compose x.val y.val) := by
  cases e
  exact (actualRegrade_self31 _ (compose x.val y.val)).symm

def actualCohsTableComp31 {p q n : ℤ} (e : p+q=n) :
    (actualCohsKLinearComplex31 B C).X p →ₗ[k]
      (actualCohsKLinearComplex31 A B).X q →ₗ[k] (actualCohsKLinearComplex31 A C).X n where
  toFun x := {
    toFun y := actualCohsTableCompCore31 ((add_comm q p).trans e) x y
    map_add' y z := by
      apply Subtype.ext
      change (actualCohsTableCompCore31 ((add_comm q p).trans e) x (y+z)).val =
        (actualCohsTableCompCore31 ((add_comm q p).trans e) x y).val +
          (actualCohsTableCompCore31 ((add_comm q p).trans e) x z).val
      simp only [actualCohsTableCompCore_read31]
      change regrade ((add_comm q p).trans e) (compose x.val (y.val+z.val)) =
        regrade ((add_comm q p).trans e) (compose x.val y.val) +
          regrade ((add_comm q p).trans e) (compose x.val z.val)
      rw [BoundedCoh.comp_add_right,actualRegrade_add31]
    map_smul' a y := by
      apply Subtype.ext
      change (actualCohsTableCompCore31 ((add_comm q p).trans e) x (a • y)).val =
        algebraMap k (P k I) a • (actualCohsTableCompCore31 ((add_comm q p).trans e) x y).val
      simp only [actualCohsTableCompCore_read31]
      change regrade ((add_comm q p).trans e) (compose x.val (algebraMap k (P k I) a • y.val)) =
        algebraMap k (P k I) a • regrade ((add_comm q p).trans e) (compose x.val y.val)
      rw [BoundedCoh.comp_smul_right,actualRegrade_smul31] }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change (actualCohsTableCompCore31 ((add_comm q p).trans e) (x+y) z).val =
      (actualCohsTableCompCore31 ((add_comm q p).trans e) x z).val +
        (actualCohsTableCompCore31 ((add_comm q p).trans e) y z).val
    simp only [actualCohsTableCompCore_read31]
    change regrade ((add_comm q p).trans e) (compose (x.val+y.val) z.val) =
      regrade ((add_comm q p).trans e) (compose x.val z.val) +
        regrade ((add_comm q p).trans e) (compose y.val z.val)
    rw [BoundedCoh.comp_add_left,actualRegrade_add31]
  map_smul' a x := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change (actualCohsTableCompCore31 ((add_comm q p).trans e) (a • x) y).val =
      algebraMap k (P k I) a • (actualCohsTableCompCore31 ((add_comm q p).trans e) x y).val
    simp only [actualCohsTableCompCore_read31]
    change regrade ((add_comm q p).trans e) (compose (algebraMap k (P k I) a • x.val) y.val) =
      algebraMap k (P k I) a • regrade ((add_comm q p).trans e) (compose x.val y.val)
    rw [BoundedCoh.comp_smul_left,actualRegrade_smul31]


theorem actualCohsTableComp_read31 {p q n : ℤ} (e : p+q=n)
    (x : (actualCohsKLinearComplex31 B C).X p) (y : (actualCohsKLinearComplex31 A B).X q) :
    (actualCohsTableComp31 e x y).val =
      regrade ((add_comm q p).trans e) (compose x.val y.val) :=
  actualCohsTableCompCore_read31 ((add_comm q p).trans e) x y

#print axioms actualCohsKLinearComplex31
#print axioms actualCohsKLinear_d_read31
#print axioms actualCohsTableCompCore_read31
#print axioms actualCohsTableComp31
#print axioms actualCohsTableComp_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
