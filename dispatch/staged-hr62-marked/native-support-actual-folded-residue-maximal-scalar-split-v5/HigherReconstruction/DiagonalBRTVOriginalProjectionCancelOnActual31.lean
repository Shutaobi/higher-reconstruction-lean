import HigherReconstruction.DiagonalBRTVOriginalProjectionCategory31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroLinear31

/-! Ordinary cancellation in the original coherent projection of any
fixed typed model, before specializing its object carriers. The exact
arrow is invertible in the given original table; no new category
structure or projector is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open CategoryTheory PointRecovery.Morita
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
variable (S : Singularity k R) {A B : Coh R}
set_option maxRecDepth 4300

theorem originalProjection_fromMap_zero_of_comp_zero31
    (f : A.M →ₗ[R] A.M) (a : A.M →ₗ[R] B.M)
    (hi : S.model.dg.Invertible (S.coh.fromMap (M:=A) (N:=B) a))
    (h : a.comp f = 0) :
    S.coh.fromMap (M:=A) (N:=A) f = 0 := by
  let U : OriginalCohCat31 R := ⟨A⟩
  let K : OriginalCohCat31 R := ⟨B⟩
  let G := OriginalCohCat31.projectionFunctor31 S
  let m : U ⟶ U := f
  let j : U ⟶ K := a
  let U₀ : Table.OriginalHZeroObj31 S.model.dg := ⟨S.coh.atModule A⟩
  let K₀ : Table.OriginalHZeroObj31 S.model.dg := ⟨S.coh.atModule B⟩
  let p : U₀ ⟶ K₀ := G.map j
  let g : U₀ ⟶ U₀ := G.map m
  obtain ⟨q',hq',_⟩ := hi
  let q : K₀ ⟶ U₀ := q'
  have hpq : p ≫ q = 𝟙 U₀ := hq'
  have hz : g ≫ p = (0 : U₀ ⟶ K₀) := by
    change G.map m ≫ G.map j = (0 : U₀ ⟶ K₀)
    rw [← G.map_comp]
    change S.coh.fromMap (M:=A) (N:=B) (a.comp f) = 0
    rw [h, map_zero]
  change g = (0 : U₀ ⟶ U₀)
  calc
    g = g ≫ 𝟙 U₀ := (CategoryTheory.Category.comp_id g).symm
    _ = g ≫ (p ≫ q) := congrArg (fun j : U₀ ⟶ U₀ => g ≫ j) hpq.symm
    _ = (g ≫ p) ≫ q := (CategoryTheory.Category.assoc g p q).symm
    _ = (0 : U₀ ⟶ K₀) ≫ q := congrArg (fun j : U₀ ⟶ K₀ => j ≫ q) hz
    _ = 0 := by
      have hh : (0 : U₀ ⟶ K₀) ≫ q = (0 : U₀ ⟶ K₀) ≫ q + (0 : U₀ ⟶ K₀) ≫ q := by
        rw [← Preadditive.add_comp, zero_add]
      exact (add_left_cancel ((add_zero _).trans hh)).symm

#print axioms originalProjection_fromMap_zero_of_comp_zero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
