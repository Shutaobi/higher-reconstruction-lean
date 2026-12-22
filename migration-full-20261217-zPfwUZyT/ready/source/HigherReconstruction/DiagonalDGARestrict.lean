import HigherReconstruction.DiagonalDGAChange
import HigherReconstruction.DiagonalEnrichedLeibniz

/-!
# Restriction on homogeneous morphisms, compatible with composition
-/
namespace HigherReconstruction.DiagonalDGA
noncomputable section
open DiagonalWeights DiagonalTower DiagonalRight DiagonalTensor DiagonalEnriched
universe u v w
variable {k : Type u} [Field k] {R : Type v} [CommRing R]
variable {φ : k →+* R} {A : Algebra.{u,w} k} {L : Algebra.{v,w} R}
namespace Morphism
variable (α : Morphism φ A L)
variable (M N : ModuleR L.source)

def resApp (n : ℤ) : (DiagonalTensor.forget φ (maps M N)).X n →ₗ[k]
    (maps (α.res M) (α.res N)).X n where
  toFun f := ⟨fun _ q t e => {
    toFun := f.val () q t e
    map_add' := map_add _
    map_smul' c x := map_smul (f.val () q t e) (φ c) (show (M.c ()).X q from x) },by
      intro X Y q r s t m a b c e g x
      exact f.property (X := ()) (Y := ()) a b c e (α.f.app r g) x⟩
  map_add' f g := by apply graded_ext; intros; rfl
  map_smul' c f := by apply graded_ext; intros; rfl

def resMaps : Chain (DiagonalTensor.forget φ (maps M N)) (maps (α.res M) (α.res N)) where
  app := α.resApp M N
  comm n f := by
    apply graded_ext
    intro X q t e x
    obtain rfl : n+q+1=t := by omega
    rw [maps_d _ X rfl]
    change _ = ((maps M N).d n f).val () q (n+q+1) ⟨e⟩ x
    exact (maps_d (M := M) (N := N) (n := n) f () (rfl : n+q=n+q) x).symm

variable {M N} {P : ModuleR L.source}

theorem res_times {n m t : ℤ} (e : n+m=t) (x : (maps N P).X n) (y : (maps M N).X m) :
    (α.resMaps M P).app t (times e x y) =
    times e ((α.resMaps N P).app n x) ((α.resMaps M N).app m y) := by
  apply graded_ext
  intros
  rfl

theorem res_identity : (α.resMaps M M).app 0 (DiagonalEnriched.one M) = DiagonalEnriched.one (α.res M) := by
  apply graded_ext
  intro X q t e x
  obtain rfl : q=t := by omega
  rfl

#print axioms resMaps
#print axioms res_times
#print axioms res_identity
end Morphism
end
end HigherReconstruction.DiagonalDGA
