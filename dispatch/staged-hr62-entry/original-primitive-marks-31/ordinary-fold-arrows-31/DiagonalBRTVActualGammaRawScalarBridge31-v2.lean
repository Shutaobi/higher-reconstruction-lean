import HigherReconstruction.DiagonalBRTVOriginalGammaRawScalar31
import HigherReconstruction.DiagonalBRTVActualGammaScalarSquares31

/-! For the actual Γ in the original S, all k-linearity reduces to
the scalar-multiples-of-identities readback of the existing raw map.
The remaining raw readback is not asserted as a property of ExactImage. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open CategoryTheory
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open Characteristic.K.HExt.Polar BRTV
open HigherReconstruction.Periodic (Cat)
open FiniteQuotient
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R]
  [DecidableEq I] [Fintype I] {E : Equation k I R} {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (p : Models E Y Γ) (J : ExactImage R Y.G Γ)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
local notation "𝒢" => originalGammaInSing31 p J

theorem originalGammaInSing31_smul_iff_raw {M N : OriginalCohCat31 R}
    (a : k) (f : M.coh.M →ₗ[R] N.coh.M) :
    (𝒢).map (X:=M) (Y:=N) ((algebraMap k R a) • f) = a • (𝒢).map (X:=M) (Y:=N) f ↔
    J.map (X:=M.coh.M) (Y:=N.coh.M) ((algebraMap k R a) • f) =
      a • J.map (X:=M.coh.M) (Y:=N.coh.M) f := by
  rw [← J.originalGammaHZeroClass31_smul_iff_raw (M:=M) (N:=N) a f]
  let W := p.includeΓ.mapH (Γ M.coh.M) (Γ N.coh.M)
  change W (J.originalGammaHZeroClass31 (M:=M) (N:=N) ((algebraMap k R a) • f)) =
    a • W (J.originalGammaHZeroClass31 (M:=M) (N:=N) f) ↔ _
  rw [← map_smul]
  exact W.injective.eq_iff

theorem originalGammaInSing31_all_smul_iff_unit :
    (∀ (M N : OriginalCohCat31 R) (a : k) (f : M.coh.M →ₗ[R] N.coh.M),
      (𝒢).map (X:=M) (Y:=N) ((algebraMap k R a) • f) = a • (𝒢).map (X:=M) (Y:=N) f) ↔
    (∀ (M : OriginalCohCat31 R) (a : k),
      J.map (X:=M.coh.M) (Y:=M.coh.M)
        ((algebraMap k R a) • (LinearMap.id : M.coh.M →ₗ[R] M.coh.M)) =
        a • Y.G.one (Γ M.coh.M)) := by
  constructor
  · intro h M a
    have h' := (p.originalGammaInSing31_smul_iff_raw J (M:=M) (N:=M) a LinearMap.id).mp
      (h M M a LinearMap.id)
    have hId : J.map (X:=M.coh.M) (Y:=M.coh.M) LinearMap.id =
      Y.G.one (Γ M.coh.M) := J.identity M.coh.M
    simpa only [hId] using h'
  · intro h M N a f
    let u : M ⟶ M := (algebraMap k R a) • (LinearMap.id : M.coh.M →ₗ[R] M.coh.M)
    have hRaw : J.map (X:=M.coh.M) (Y:=M.coh.M) u =
        a • J.map (X:=M.coh.M) (Y:=M.coh.M) LinearMap.id :=
      (h M a).trans (congrArg (fun x => a • x) (J.identity M.coh.M).symm)
    have hUnit : (𝒢).map u = a • (𝟙 ((𝒢).obj M) : (𝒢).obj M ⟶ (𝒢).obj M) :=
      ((p.originalGammaInSing31_smul_iff_raw J (M:=M) (N:=M) a LinearMap.id).mpr hRaw).trans
        (congrArg (fun x => a • x) ((𝒢).map_id M))
    have hSplit : (((algebraMap k R a) • f : M.coh.M →ₗ[R] N.coh.M) : M ⟶ N) =
        u ≫ (show M ⟶ N from f) := by
      apply LinearMap.ext
      intro x
      exact (f.map_smul (algebraMap k R a) x).symm
    calc
      (𝒢).map (X:=M) (Y:=N) ((algebraMap k R a) • f) =
          (𝒢).map (u ≫ (show M ⟶ N from f)) :=
        congrArg (fun x : M ⟶ N => (𝒢).map x) hSplit
      _ = (𝒢).map u ≫ (𝒢).map (X:=M) (Y:=N) f := (𝒢).map_comp _ _
      _ = (a • (𝟙 ((𝒢).obj M) : (𝒢).obj M ⟶ (𝒢).obj M)) ≫ (𝒢).map (X:=M) (Y:=N) f :=
        congrArg (fun x : (𝒢).obj M ⟶ (𝒢).obj M => x ≫ (𝒢).map (X:=M) (Y:=N) f) hUnit
      _ = a • (𝒢).map (X:=M) (Y:=N) f :=
        Table.original_hzero_post_scalarUnit31 (L:=p.singular.model.dg) ((𝒢).map (X:=M) (Y:=N) f) a

#print axioms originalGammaInSing31_smul_iff_raw
#print axioms originalGammaInSing31_all_smul_iff_unit
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end
