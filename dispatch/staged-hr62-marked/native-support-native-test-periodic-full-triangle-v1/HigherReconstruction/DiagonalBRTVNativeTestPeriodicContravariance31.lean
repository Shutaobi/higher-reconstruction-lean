import HigherReconstruction.DiagonalBRTVNativeTestPeriodicCovariance31
import HigherReconstruction.DiagonalBRTVNativeTestContravariantExact31

/-! The actual periodic grade spaces read the three true native
contravariant parts of the same Test. Composition is the original
graded product, with literal degree transports only. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
open DiagonalClasses (onH)
universe u v
variable {k : Type u} [Field k] {S : Type v} {T : Table.{u,u,v} k S}
    {X Y Z : S} (t : T.Test X Y Z)
local notation "C₀" => actualNativeTestPeriodicCat31 T
local notation "gr" => actualNativeTestPeriodicGrade31 T
local notation "Exact₀" => HigherReconstruction.Periodic.Exact
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private theorem nativePeriodicGrade_pre0_31 {A B C : S}
    (a : T.ZMap A B 0) {n : ℤ} (y : T.Hom B C n) :
    (C₀).pre (gr A B 0 (Table.degreeZero a)).property C n n (zero_add n) (gr B C n y) =
      gr A C n (onH (Table.pre C a) n y) :=
  (actualNativeTestPeriodicGrade_pre31 T (zero_add n) (Table.degreeZero a) y).trans
    (congrArg (gr A C n) (Table.preH a y).symm)

theorem actualNativeTestPeriodic_ctrFirst31 (ht : t.represents) (W : S) (p n : ℤ) (e : p+1=n) :
    Exact₀
      ((C₀).pre (gr X Y 0 (Table.degreeZero t.f)).property W p p (zero_add p))
      ((C₀).pre (gr Z X (0+1) (actualNativeTestConnectingClass31 t ht)).property W p n
        (show (0+1)+p=n by omega)) := by
  subst n
  exact exact_periodicGrade31 (gr Y W p) (gr X W p) (gr Z W (p+1))
    (onH (Table.pre W t.f) p)
    (fun x => T.comp (show p+(0+1)=p+1 by omega) x (actualNativeTestConnectingClass31 t ht)) _ _
    (nativePeriodicGrade_pre0_31 t.f)
    (fun x => actualNativeTestPeriodicGrade_pre31 T (show (0+1)+p=p+1 by omega)
      (actualNativeTestConnectingClass31 t ht) x)
    (actualNativeTest_contravariantFirstExact31 t W ht p)

theorem actualNativeTestPeriodic_ctrMiddle31 (ht : t.represents) (W : S) (p n : ℤ) (e : p+1=n) :
    Exact₀
      ((C₀).pre (gr Z X (0+1) (actualNativeTestConnectingClass31 t ht)).property W p n
        (show (0+1)+p=n by omega))
      ((C₀).pre (gr Y Z 0 (Table.degreeZero t.i)).property W n n (zero_add n)) := by
  subst n
  exact exact_periodicGrade31 (gr X W p) (gr Z W (p+1)) (gr Y W (p+1))
    (fun x => T.comp (show p+(0+1)=p+1 by omega) x (actualNativeTestConnectingClass31 t ht))
    (onH (Table.pre W t.i) (p+1)) _ _
    (fun x => actualNativeTestPeriodicGrade_pre31 T (show (0+1)+p=p+1 by omega)
      (actualNativeTestConnectingClass31 t ht) x)
    (nativePeriodicGrade_pre0_31 t.i)
    (actualNativeTest_contravariantMiddleExact31 t W ht p)

theorem actualNativeTestPeriodic_ctrTail31 (ht : t.represents) (W : S) (n : ℤ) :
    Exact₀
      ((C₀).pre (gr Y Z 0 (Table.degreeZero t.i)).property W n n (zero_add n))
      ((C₀).pre (gr X Y 0 (Table.degreeZero t.f)).property W n n (zero_add n)) := by
  obtain ⟨p,rfl⟩ : ∃ p : ℤ, p+1=n := ⟨n-1,by omega⟩
  exact exact_periodicGrade31 (gr Z W (p+1)) (gr Y W (p+1)) (gr X W (p+1))
    (onH (Table.pre W t.i) (p+1)) (onH (Table.pre W t.f) (p+1)) _ _
    (nativePeriodicGrade_pre0_31 t.i) (nativePeriodicGrade_pre0_31 t.f)
    (actualNativeTest_contravariantTailExact31 t W ht p)

#print axioms actualNativeTestPeriodic_ctrFirst31
#print axioms actualNativeTestPeriodic_ctrMiddle31
#print axioms actualNativeTestPeriodic_ctrTail31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
