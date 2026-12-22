import HigherReconstruction.DiagonalEnrichedExternal
import HigherReconstruction.DiagonalDualHomGrade

/-!
# The actual augmented direct system Φ(U⊗Tᵣ*) → ΦU

All transition maps are induced by S-linear degree-zero closed maps,
and are maps of right L-modules in the one-object model.
-/
namespace HigherReconstruction.DiagonalDualProbe
noncomputable section
open FormalDiagonalHessian DiagonalDual DiagonalRight DiagonalCurved DiagonalRect DiagonalWeights
universe u v
variable {A : Type u} [CommRing A] {p : Periodic A}
    {M : Type u} [AddCommGroup M] [Module (Periodic A) M] [Module A M]
    [IsScalarTower A (Periodic A) M]
open DiagonalTower DiagonalCech DiagonalEnriched
variable {J : Type v} (Y U : Probe A p) (x : J → A)

abbrev raised (s : List J) (r : ℕ) := (stage U (fun i => x i ^ (r+1)) s).bundle

def projectRep (s : List J) (r : ℕ) : Natural (rep (raised U x s r).obj) (rep U.obj) :=
  postMap _ _ (project (Periodic A) U.space s)
    (proj_part U _ s) (by
      intro z
      change U.obj.D _ = project _ _ s ((stage U (fun i => x i ^ (r+1)) s).d z)
      rw [stage_D]
      exact (project_D _ _ _ _).symm)

def nextRep (s : List J) (r : ℕ) :
    Natural (rep (raised U x s r).obj) (rep (raised U x s (r+1)).obj) :=
  postMap _ _ (advance U.space (fun i => algebraMap A (Periodic A) (x i)) s)
    (move_part U _ _ x s) (by
      intro z
      change (stage U (fun i => x i ^ (r+1+1)) s).d _ =
        advance U.space _ s ((stage U (fun i => x i ^ (r+1)) s).d z)
      rw [stage_D,stage_D]
      apply advance_D
      intro i
      rw [pow_succ (x i) (r+1),map_mul])

def diagram (s : List J) : Diagram (phi Y U) where
  stage r := phi Y (raised U x s r)
  up r := restrictNat Y (nextRep U x s r)
  leg r := restrictNat Y (projectRep U x s r)
  compatible X i n f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    exact project_advance (M := U.space) (fun j => algebraMap A (Periodic A) (x j)) s (f.val z)

theorem leg_val (s : List J) (r : ℕ) (X : (alg Y).Obj) (n : ℤ)
    (z : (hom Y.obj (raised U x s r).obj).X n) :
    ((((diagram Y U x s).leg r).atObj X).app n z).val =
      (project (Periodic A) U.space s).comp z.val := rfl

theorem up_val (s : List J) (r : ℕ) (X : (alg Y).Obj) (n : ℤ)
    (z : (hom Y.obj (raised U x s r).obj).X n) :
    ((((diagram Y U x s).up r).atObj X).app n z).val =
      (advance U.space (fun i => algebraMap A (Periodic A) (x i)) s).comp z.val := rfl

#print axioms diagram
#print axioms leg_val
#print axioms up_val
end
end HigherReconstruction.DiagonalDualProbe
