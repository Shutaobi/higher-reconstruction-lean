import HigherReconstruction.DiagonalBRTVCWBoundedOmegaDifferential
import HigherReconstruction.DiagonalBRTVCWCofaceNaturality

/-! Naturality of the actual normalized coface at arbitrary target
Ω-stage. The front term uses the checked twisted-action naturality.
The extra prepend mate will transport a true (9.1) transition. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCofaceNaturality
open scoped TensorProduct BigOperators
open GenericRaw (RowAt)
open GenericFaceCore (readPacked adjacent back face_zero face_adjacent face_back coface_face_sum)
open GenericTensorDescend (coface ext_packed)
open BoundedOmegaDifferential (stageMap_acts)
open CofaceNaturality (atStage_pack)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N T : Coh R}

private theorem post_face (n t : ℕ) (f : N.M →ₗ[R] T.M) (g : RowAt k M N n t)
    (j : Fin (n+2)) (w : Fin (n+1) → R) (x : stage k M 0) :
    GenericFaceCore.face k M n t (readPacked k M n t ((atStage k (M:=N) (N:=T) t f).comp g)) j w x =
      atStage k (M:=N) (N:=T) t f (GenericFaceCore.face k M n t (readPacked k M n t g) j w x) := by
  cases j using Fin.cases with
  | zero =>
    simp only [face_zero]
    exact (LinearMap.congr_fun (stageMap_acts k f t (w 0)) (g (GenericRaw.pack k M n (Fin.tail w) x))).symm
  | succ j =>
    cases j using Fin.lastCases with
    | last => simp only [face_back, back, readPacked, LinearMap.comp_apply]
    | cast j => simp only [face_adjacent, adjacent, readPacked, LinearMap.comp_apply]

theorem coface_post_stage (n t : ℕ) (f : N.M →ₗ[R] T.M) (g : RowAt k M N n t) :
    coface k R M (N:=T) n t ((atStage k (M:=N) (N:=T) t f).comp g) =
      (atStage k (M:=N) (N:=T) t f).comp (coface k R M (N:=N) n t g) := by
  apply ext_packed k R M (stage k T t) (n+1)
  intro w x
  change readPacked k M (n+1) t (coface k R M (N:=T) n t ((atStage k t f).comp g)) w x =
    atStage k (M:=N) (N:=T) t f (readPacked k M (n+1) t (coface k R M (N:=N) n t g) w x)
  rw [coface_face_sum, coface_face_sum, map_neg, map_sum]
  simp only [map_smul, post_face]

private theorem pre_face (n t : ℕ) (f : M.M →ₗ[R] N.M) (g : RowAt k N T n t)
    (j : Fin (n+2)) (w : Fin (n+1) → R) (x : stage k M 0) :
    GenericFaceCore.face k M n t (readPacked k M n t (g.comp (atStage k (M:=M) (N:=N) n f))) j w x =
      GenericFaceCore.face k N n t (readPacked k N n t g) j w (f x) := by
  cases j using Fin.cases with
  | zero =>
    simp only [face_zero]
    change StalkStages.acts k T t (w 0)
        (g (atStage k (M:=M) (N:=N) n f (GenericRaw.pack k M n (Fin.tail w) x))) =
      StalkStages.acts k T t (w 0) (g (GenericRaw.pack k N n (Fin.tail w) (f x)))
    rw [atStage_pack]
  | succ j =>
    cases j using Fin.lastCases with
    | last =>
      simp only [face_back, back, readPacked, LinearMap.comp_apply, atStage_pack]
      exact congrArg (fun y : stage k N 0 => g (GenericRaw.pack k N n (Fin.init w) y))
        (f.map_smul (w (Fin.last n)) x)
    | cast j => simp only [face_adjacent, adjacent, readPacked, LinearMap.comp_apply, atStage_pack]

theorem coface_pre_stage (n t : ℕ) (f : M.M →ₗ[R] N.M) (g : RowAt k N T n t) :
    coface k R M (N:=T) n t (g.comp (atStage k (M:=M) (N:=N) n f)) =
      (coface k R N (N:=T) n t g).comp (atStage k (M:=M) (N:=N) (n+1) f) := by
  apply ext_packed k R M (stage k T t) (n+1)
  intro w x
  change readPacked k M (n+1) t (coface k R M (N:=T) n t (g.comp (atStage k n f))) w x =
    coface k R N (N:=T) n t g (atStage k (M:=M) (N:=N) (n+1) f (GenericRaw.pack k M (n+1) w x))
  rw [atStage_pack]
  change readPacked k M (n+1) t (coface k R M (N:=T) n t (g.comp (atStage k n f))) w x =
    readPacked k N (n+1) t (coface k R N (N:=T) n t g) w (f x)
  rw [coface_face_sum, coface_face_sum]
  simp only [pre_face]

theorem prepend_post_stage (n t : ℕ) (f : N.M →ₗ[R] T.M) (g : RowAt k M N n t) :
    GenericRaw.prepend k (M:=M) (N:=T) n t ((atStage k (M:=N) (N:=T) t f).comp g) =
      (atStage k (M:=N) (N:=T) (t+1) f).comp (GenericRaw.prepend k (M:=M) (N:=N) n t g) :=
  LinearMap.lTensor_comp (Reduced k R) g (atStage k (M:=N) (N:=T) t f)

#print axioms coface_post_stage
#print axioms coface_pre_stage
#print axioms prepend_post_stage
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCofaceNaturality
end
