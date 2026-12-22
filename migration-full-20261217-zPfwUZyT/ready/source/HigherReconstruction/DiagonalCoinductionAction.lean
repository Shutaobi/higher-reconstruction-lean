import HigherReconstruction.DiagonalCoinductionScalars

/-! # Graded precomposition by regular orbit maps is an R-linear right action -/
namespace HigherReconstruction.DiagonalDGA
noncomputable section
open DiagonalWeights DiagonalTower DiagonalRight DiagonalTensor DiagonalEnriched
open DiagonalClasses DiagonalAction
universe u v w
variable {k : Type u} [Field k] {R : Type v} [CommRing R] {n q t r s : ℤ}
variable {φ : k →+* R} {A : Algebra.{u,w} k} {L : Algebra.{v,w} R}
namespace Morphism
variable (α : Morphism φ A L)

variable {M : ModuleR L.source} {N : ModuleR A.source}

def transposeAt (e : n+q=t) (z : (maps (α.res M) N).X n) :
    (M.c ()).X q →ₗ[R] (α.cochain N).X t where
  toFun x := times e z (α.orbit M x)
  map_add' x y := by rw [orbit_add,times_add]
  map_smul' a x := by
    apply graded_ext
    intro X r s h y
    let y' : L.c.X r := y
    change (times e z (α.orbit M (a • x))).val () r s ⟨h⟩ y' =
      z.val () (q+r) s ⟨by omega⟩ (M.act (X:=()) (Y:=()) q r _ rfl (a • y') x)
    rw [times_at e _ _ _ _ rfl,orbit_eq]
    apply congrArg (z.val () (q+r) s ⟨by omega⟩)
    rw [map_smul,map_smul,LinearMap.smul_apply]

theorem transpose_eval (e : n+q=t) (z : (maps (α.res M) N).X n) (x : (M.c ()).X q)
    (h : t+r=s) (y : L.c.X r) :
    (α.transposeAt e z x).val () r s ⟨h⟩ y =
      z.val () (q+r) s ⟨by omega⟩ (M.act (X:=()) (Y:=()) q r _ rfl y x) := rfl

def coAction (N : ModuleR A.source) (n q t : ℤ) (e : n+q=t) :
    L.c.X q →ₗ[R] (α.cochain N).X n →ₗ[R] (α.cochain N).X t where
  toFun x := {
    toFun z := α.transposeAt (M:=L.reg) e z x
    map_add' _ _ := rfl
    map_smul' a z := by
      apply graded_ext
      intro X r s h y
      let y' : L.c.X r := y
      change z.val () (q+r) s ⟨by omega⟩ (a • L.m rfl x y') =
        z.val () (q+r) s ⟨by omega⟩ (L.m rfl x (a • y'))
      rw [map_smul (L.m rfl x) a y'] }
  map_add' x y := LinearMap.ext (fun z => map_add (α.transposeAt (M:=L.reg) e z) x y)
  map_smul' a x := LinearMap.ext (fun z => map_smul (α.transposeAt (M:=L.reg) e z) a x)

theorem coAction_eq (e : n+q=t) (x : L.c.X q) (z : (α.cochain N).X n) :
    α.coAction N n q t e x z = times e (M:=α.res L.reg) z (α.orbit L.reg x) := rfl

#print axioms transposeAt
#print axioms coAction
end Morphism
end
end HigherReconstruction.DiagonalDGA
