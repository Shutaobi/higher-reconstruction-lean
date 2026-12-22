import HigherReconstruction.HHPeriodTriangles
import HigherReconstruction.DiagonalBRTVActualOriginalPeriodicNativeTest31
import HigherReconstruction.DiagonalBRTVNativeTestCovariantFirstExact31
import HigherReconstruction.DiagonalBRTVNativeTestCovariantRemainingExact31

/-! Transport genuine native covariant exactness to the original
periodic Cat's actual three grade spaces. The six-law Triangle
predicate is not claimed until the contravariant laws are proved. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
open DiagonalClasses (onH)
universe u v
variable {k : Type u} [Field k] {S : Type v} {T : Table.{u,u,v} k S}
    {X Y Z : S} (t : T.Test X Y Z)
local notation "C₀" => actualNativeTestPeriodicCat31 T
local notation "gr" => actualNativeTestPeriodicGrade31 T
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem exact_periodicGrade31 {A B C A' B' C' : Type u}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    (eA : A ≃+ A') (eB : B ≃+ B') (eC : C ≃+ C')
    (f : A → B) (g : B → C) (F : A' →+ B') (G : B' →+ C')
    (hf : ∀ a, F (eA a) = eB (f a)) (hg : ∀ b, G (eB b) = eC (g b))
    (h : ∀ b, g b=0 ↔ ∃ a, f a=b) : HigherReconstruction.Periodic.Exact F G := by
  intro b'
  obtain ⟨b,rfl⟩ := eB.surjective b'
  constructor
  · intro hG
    have hg0 := eC.injective ((hg b).symm.trans (hG.trans (map_zero eC).symm))
    obtain ⟨a,ha⟩ := (h b).mp hg0
    exact ⟨eA a,(hf a).trans (congrArg eB ha)⟩
  · rintro ⟨a',ha'⟩
    obtain ⟨a,rfl⟩ := eA.surjective a'
    have ha := eB.injective ((hf a).symm.trans ha')
    exact (hg b).trans ((congrArg eC ((h b).mpr ⟨a,ha⟩)).trans (map_zero eC))

private theorem nativePeriodicGrade_post0_31 {A B C : S}
    (b : T.ZMap B C 0) {n : ℤ} (x : T.Hom A B n) :
    (C₀).post (gr B C 0 (Table.degreeZero b)).property A n n (add_zero n) (gr A B n x) =
      gr A C n (onH (Table.post A b) n x) :=
  (actualNativeTestPeriodicGrade_post31 T (add_zero n) x (Table.degreeZero b)).trans
    (congrArg (gr A C n) (Table.postH b x).symm)

theorem actualNativeTestPeriodic_covFirst31 (ht : t.represents) (W : S) (n : ℤ) :
    HigherReconstruction.Periodic.Exact
      ((C₀).post (gr X Y 0 (Table.degreeZero t.f)).property W n n (add_zero n))
      ((C₀).post (gr Y Z 0 (Table.degreeZero t.i)).property W n n (add_zero n)) :=
  exact_periodicGrade31 (gr W X n) (gr W Y n) (gr W Z n)
    (onH (Table.post W t.f) n) (onH (Table.post W t.i) n) _ _
    (nativePeriodicGrade_post0_31 t.f) (nativePeriodicGrade_post0_31 t.i)
    (actualNativeTest_covariantFirstExact31 t ht W n)

theorem actualNativeTestPeriodic_covMiddle31 (ht : t.represents) (W : S) (n : ℤ) :
    HigherReconstruction.Periodic.Exact
      ((C₀).post (gr Y Z 0 (Table.degreeZero t.i)).property W n n (add_zero n))
      ((C₀).post (gr Z X (0+1) (actualNativeTestConnectingClass31 t ht)).property W n (n+1) rfl) :=
  exact_periodicGrade31 (gr W Y n) (gr W Z n) (gr W X (n+1))
    (onH (Table.post W t.i) n)
    (fun z => T.comp (show (0+1)+n=n+1 by omega) (actualNativeTestConnectingClass31 t ht) z) _ _
    (nativePeriodicGrade_post0_31 t.i)
    (fun z => actualNativeTestPeriodicGrade_post31 T rfl z (actualNativeTestConnectingClass31 t ht))
    (actualNativeTest_covariantMiddleExact31 t ht W n)

theorem actualNativeTestPeriodic_covTail31 (ht : t.represents) (W : S) (n : ℤ) :
    HigherReconstruction.Periodic.Exact
      ((C₀).post (gr Z X (0+1) (actualNativeTestConnectingClass31 t ht)).property W n (n+1) rfl)
      ((C₀).post (gr X Y 0 (Table.degreeZero t.f)).property W (n+1) (n+1) (add_zero (n+1))) :=
  exact_periodicGrade31 (gr W Z n) (gr W X (n+1)) (gr W Y (n+1))
    (fun z => T.comp (show (0+1)+n=n+1 by omega) (actualNativeTestConnectingClass31 t ht) z)
    (onH (Table.post W t.f) (n+1)) _ _
    (fun z => actualNativeTestPeriodicGrade_post31 T rfl z (actualNativeTestConnectingClass31 t ht))
    (nativePeriodicGrade_post0_31 t.f) (actualNativeTest_covariantTailExact31 t ht W n)

#print axioms exact_periodicGrade31
#print axioms actualNativeTestPeriodic_covFirst31
#print axioms actualNativeTestPeriodic_covMiddle31
#print axioms actualNativeTestPeriodic_covTail31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
