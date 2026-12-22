import HigherReconstruction.DiagonalBRTVOriginalResidueIdentNonzero31
import HigherReconstruction.DiagonalBRTVOriginalResidueEndCycle31
import HigherReconstruction.DiagonalEnrichedBoundaries

/-!
Two checks at the exact original residue mark: it cannot have an
identity primitive, and projecting its actual ordinary scalar
endomorphisms to H⁰ is injective. Both use the real normalized
point's nonzero identity, not an assumed nonzero label.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight
open HigherReconstruction.Periodic (Cat)
open DiagonalClasses (cycles cls exacts)
open DiagonalEnriched (boundary_at)
open Axis.MatrixBar.FirstJet
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {J : Type v} [Fintype J] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
variable (U : Raw A e Z K) (nz : A.potential ≠ 0)
local notation "K₀" => Coh.residue R
private abbrev ordinaryResidueEnd31 (R : Type u) [CommRing R] [IsLocalRing R] :=
  (Coh.residue R).M →ₗ[R] (Coh.residue R).M

local notation "End₀" => ordinaryResidueEnd31 R
local notation "a₀" => U.singular.coh.atModule K₀
local notation "T₀" => U.singular.model.dg
private abbrev originalResidueCochain31 : Cochain.{u,u} k :=
  Table.hom U.singular.model.dg
    (U.singular.coh.atModule (Coh.residue R)) (U.singular.coh.atModule (Coh.residue R))
local notation "D₀" => originalResidueCochain31 U

include nz

theorem Raw.originalResidue_no_epsilon31 :
    ¬ ∃ h : (D₀).X (-1), (D₀).d (-1) h = (T₀).id a₀ := by
  rintro ⟨h,hh⟩
  let z : cycles (D₀) 0 := ⟨(T₀).id a₀,(T₀).closed a₀⟩
  let y : (D₀).X ((-1:ℤ)+1) := by
    change (D₀).X 0
    exact z.val
  have hy : y ∈ DiagonalEnriched.boundaries (D₀) ((-1:ℤ)+1) :=
    (boundary_at (D:=(D₀)) (n:=(-1:ℤ)) y).mpr ⟨h,hh⟩
  have hz : z ∈ exacts (D₀) 0 := by
    change z.val ∈ DiagonalEnriched.boundaries (D₀) 0
    exact hy
  exact U.originalResidue_ident_ne_zero31 nz ((Submodule.Quotient.mk_eq_zero (exacts (D₀) 0)).mpr hz)

theorem Raw.originalResidue_fromMap_injective31 :
    Function.Injective (fun f : End₀ => U.singular.coh.fromMap (M:=K₀) (N:=K₀) f) := by
  intro f g hf
  have hf₀ : U.singular.coh.fromMap (M:=K₀) (N:=K₀) f =
    U.singular.coh.fromMap (M:=K₀) (N:=K₀) g := hf
  let s := Source.presentation A e
  let h := A.normalized.chart.h
  let a := (T₀).ident a₀
  have hp (f : End₀) : U.singular.coh.fromMap (M:=K₀) (N:=K₀) f =
      originalResidueEndCoeff31 s h f • a := by
    let c := originalResidueEndCoeff31 s h f
    calc
      _ = U.singular.coh.fromMap (M:=K₀) (N:=K₀) ((algebraMap k R c) • (LinearMap.id : End₀)) :=
        congrArg (U.singular.coh.fromMap (M:=K₀) (N:=K₀)) (originalResidueEnd_scalar31 s h f)
      _ = _ :=
        (U.singular.coh.scalar (M:=K₀) (N:=K₀) c (LinearMap.id : End₀)).trans
          (congrArg (fun x => c • x) (U.singular.coh.one K₀))
  have hv : (originalResidueEndCoeff31 s h f - originalResidueEndCoeff31 s h g) • a = 0 := by
    rw [sub_smul, ← hp f, ← hp g, hf₀, sub_self]
  have hc : originalResidueEndCoeff31 s h f = originalResidueEndCoeff31 s h g :=
    sub_eq_zero.mp ((smul_eq_zero.mp hv).resolve_right (U.originalResidue_ident_ne_zero31 nz))
  exact (originalResidueEnd_scalar31 s h f).trans
    ((congrArg (fun t => (algebraMap k R t) • (LinearMap.id : End₀)) hc).trans
      (originalResidueEnd_scalar31 s h g).symm)

#print axioms Raw.originalResidue_no_epsilon31
#print axioms Raw.originalResidue_fromMap_injective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source
end
