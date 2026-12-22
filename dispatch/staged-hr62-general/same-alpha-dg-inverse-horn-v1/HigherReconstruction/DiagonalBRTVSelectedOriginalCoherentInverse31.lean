import HigherReconstruction.DiagonalBRTVSelectedOriginalCommonMatch31
import HigherReconstruction.DiagonalBRTVCoherentInverseData31
import HigherReconstruction.DiagonalBRTVBoundedQuotientProjectionBoundary31

/-! The two classes already read from the common localization in the
original S now have actual coherent inverse representatives there.
Their equality to the original class and to the common inverse class
comes from the fixed previous readbacks, not a new comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian MvPowerSeries PointRecovery PointRecovery.Morita
open DiagonalClasses (cycles cls)
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
variable (hb : DiagonalMixed.Splits F b) (S : Singularity k R) (pv : Koszul s S)
variable (params : Parameters k I) (hF : F ≠ 0)
local notation "C₀" => s.cokernel (point hb)
local notation "N₀" => Coh.residue R
local notation "x₀" => S.coh.atModule C₀
local notation "y₀" => S.coh.atModule N₀
local notation "T" => S.model.dg

def selectedOriginalCoherentInverse31 : Table.CoherentInverseData31
    (selectedOriginalCommonMatch31 s h hb S pv params hF).f
    (selectedOriginalCommonMatch31 s h hb S pv params hF).g := by
  let m := selectedOriginalCommonMatch31 s h hb S pv params hF
  let eC : (T).ZMap x₀ x₀ 0 := ⟨(T).id x₀,(T).closed x₀⟩
  let eN : (T).ZMap y₀ y₀ 0 := ⟨(T).id y₀,(T).closed y₀⟩
  let zC := (T).zcomp (zero_add (0:ℤ)) m.g m.f
  let zN := (T).zcomp (zero_add (0:ℤ)) m.f m.g
  have eCc : Table.degreeZero eC =
      S.coh.fromMap (M:=C₀) (N:=C₀) LinearMap.id := (S.coh.one C₀).symm
  have eNc : Table.degreeZero eN =
      S.coh.fromMap (M:=N₀) (N:=N₀) LinearMap.id := (S.coh.one N₀).symm
  have hcC : Table.degreeZero zC =
      S.coh.fromMap (M:=C₀) (N:=C₀) LinearMap.id :=
    ((T).comp_cls (zero_add (0:ℤ)) m.g m.f).symm.trans (m.gf.trans eCc)
  have hcN : Table.degreeZero zN =
      S.coh.fromMap (M:=N₀) (N:=N₀) LinearMap.id :=
    ((T).comp_cls (zero_add (0:ℤ)) m.f m.g).symm.trans (m.fg.trans eNc)
  have aExists := (Projection.fromMap_rep_iff_boundary31 S.coh (M:=C₀) (N:=C₀)
    LinearMap.id eC zC eCc).mp hcC
  have bExists := (Projection.fromMap_rep_iff_boundary31 S.coh (M:=N₀) (N:=N₀)
    LinearMap.id eN zN eNc).mp hcN
  exact Table.coherentInverseDataOfTwo31 m.f m.g
    (Classical.choose aExists) (Classical.choose bExists)
    (Classical.choose_spec aExists) (Classical.choose_spec bExists)

#print axioms selectedOriginalCoherentInverse31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
