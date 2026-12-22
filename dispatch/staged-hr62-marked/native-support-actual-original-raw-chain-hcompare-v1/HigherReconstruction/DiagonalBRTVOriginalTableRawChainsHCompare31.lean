import HigherReconstruction.DiagonalBRTVOriginalTableRawChains31
import HigherReconstruction.DiagonalBRTVOriginalTableRawSumRepresentativeOperations31

/-! Actual H* comparison for the original table's raw periodic Chains,
on the original cycles. The cocycle unit and composition match the
same native representatives, including the incoming/outgoing order. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
open DiagonalClasses (cls)
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S)
  (dist : actualTableRawSumDistType31 T)
local notation "B₀" => actualTableRawChains31 T dist

def actualTableRawChainsCycleEquiv31 (X Y : S) (i : ℤ) :
    T.ZMap X Y i ≃ₗ[k] (B₀).Cy X Y i :=
  actualTableRawSumCycleEquiv31 T X Y i

def actualTableRawChainsHCompare31 (X Y : S) (i : ℤ) :
    T.Hom X Y i ≃ₗ[k] (B₀).H X Y i :=
  actualTableRawSumHCohomEquiv31 T X Y i

theorem actualTableRawChainsHCompare_cls31 {X Y : S} {i : ℤ} (x : T.ZMap X Y i) :
    actualTableRawChainsHCompare31 T dist X Y i (cls (T.hom X Y) i x) =
      (B₀).cls X Y i (actualTableRawChainsCycleEquiv31 T dist X Y i x) :=
  actualTableRawSumHCohomEquiv_cls31 T X Y i x

theorem actualTableRawChainsHCompare_one31 (X : S) :
    actualTableRawChainsHCompare31 T dist X X 0 (T.ident X) = (B₀).cls X X 0 ((B₀).one X) := by
  let x : T.ZMap X X 0 := ⟨T.id X,T.closed X⟩
  have h : actualTableRawChainsCycleEquiv31 T dist X X 0 x = (B₀).one X :=
    Subtype.ext (actualTableRawSumCycleEquiv_one_val31 T X)
  exact (actualTableRawChainsHCompare_cls31 T dist x).trans (congrArg ((B₀).cls X X 0) h)

theorem actualTableRawChainsHCompare_mul31 {X Y Z : S} {i j : ℤ}
    (a : T.ZMap X Y i) (b : T.ZMap Y Z j) :
    actualTableRawChainsHCompare31 T dist X Z (i+j)
        (T.comp (add_comm j i) (cls (T.hom Y Z) j b) (cls (T.hom X Y) i a)) =
      (B₀).cls X Z (i+j) ((B₀).mul (actualTableRawChainsCycleEquiv31 T dist X Y i a)
        (actualTableRawChainsCycleEquiv31 T dist Y Z j b)) := by
  have h :
      actualTableRawChainsCycleEquiv31 T dist X Z (i+j) (T.zcomp (add_comm j i) b a) =
        (B₀).mul (actualTableRawChainsCycleEquiv31 T dist X Y i a)
          (actualTableRawChainsCycleEquiv31 T dist Y Z j b) :=
    Subtype.ext (actualTableRawSumCycleEquiv_zcomp_val31 T (add_comm j i) b a)
  exact (actualTableRawSumHCohomEquiv_comp31 T (add_comm j i) b a).trans
    (congrArg ((B₀).cls X Z (i+j)) h)

#print axioms actualTableRawChainsCycleEquiv31
#print axioms actualTableRawChainsHCompare31
#print axioms actualTableRawChainsHCompare_cls31
#print axioms actualTableRawChainsHCompare_one31
#print axioms actualTableRawChainsHCompare_mul31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
