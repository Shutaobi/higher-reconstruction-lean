import HigherReconstruction.DiagonalBRTVNativeTestProjectionNormalized31
import HigherReconstruction.DiagonalBRTVNativeConeProjectionExact31
import HigherReconstruction.DiagonalBRTVNativeTestConeIncludeNaturality31

/-! The second and third covariant exactness laws, with the genuine
same Test connecting class. Inclusion, projection, and check are
the original chain operations; the representing quasi supplies
only the transfer of their exact same classes. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
open DiagonalClasses (onH onH_bij)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S} {X Y Z : S}
variable (c : L.Test X Y Z)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem actualNativeTest_covariantMiddleExact31 (hc : c.represents) (W : S) (n : ℤ)
    (z : L.Hom W Z n) :
    L.comp (show (0+1)+n=n+1 by omega) (actualNativeTestConnectingClass31 c hc) z = 0 ↔
      ∃ y : L.Hom W Y n, onH (Table.post W c.i) n y = z := by
  obtain ⟨a,ha⟩ := (onH_bij (c.check W) (hc W) n).surjective z
  have he := actualNativeTestProjection_matchesCompNormalized31 c hc n a
  rw [ha] at he
  rw [← he,actualNativeConeMiddleExact31]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨y, (actualNativeTestConeInclude_checkH31 c W n y).symm.trans ?_⟩
    exact (congrArg (onH (c.check W) n) hy).trans ha
  · rintro ⟨y,hy⟩
    refine ⟨y,(onH_bij (c.check W) (hc W) n).injective ?_⟩
    exact (actualNativeTestConeInclude_checkH31 c W n y).trans (hy.trans ha.symm)

theorem actualNativeTest_covariantTailExact31 (hc : c.represents) (W : S) (n : ℤ)
    (x : L.Hom W X (n+1)) :
    onH (Table.post W c.f) (n+1) x = 0 ↔
      ∃ z : L.Hom W Z n,
        L.comp (show (0+1)+n=n+1 by omega) (actualNativeTestConnectingClass31 c hc) z = x := by
  rw [actualNativeConeTailExact31]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨onH (c.check W) n a,
      (actualNativeTestProjection_matchesCompNormalized31 c hc n a).symm.trans ha⟩
  · rintro ⟨z,hz⟩
    obtain ⟨a,ha⟩ := (onH_bij (c.check W) (hc W) n).surjective z
    refine ⟨a,(actualNativeTestProjection_matchesCompNormalized31 c hc n a).trans ?_⟩
    rw [ha]
    exact hz

#print axioms actualNativeTest_covariantMiddleExact31
#print axioms actualNativeTest_covariantTailExact31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
