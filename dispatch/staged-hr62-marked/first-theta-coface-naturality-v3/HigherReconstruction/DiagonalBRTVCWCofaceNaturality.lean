import HigherReconstruction.DiagonalBRTVSYStalkGenericFaceCore

/-! Naturality of the *actual* normalized coface with target stage zero.
The outer face uses genuine R-linearity, not k-linearity alone. This
computes both mates needed for the full bounded mixed differential. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CofaceNaturality
open scoped TensorProduct BigOperators
open GenericRaw (RowAt)
open GenericFaceCore (readPacked front adjacent back face_zero face_adjacent face_back coface_face_sum)
open GenericTensorDescend (coface ext_packed)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N T : Coh R}

private theorem post_face (n : ℕ) (f : N.M →ₗ[R] T.M) (g : RowAt k M N n 0)
    (j : Fin (n+2)) (w : Fin (n+1) → R) (x : stage k M 0) :
    GenericFaceCore.face k M n 0 (readPacked k M n 0 ((atZero k (M:=N) (N:=T) f).comp g)) j w x =
      atZero k (M:=N) (N:=T) f (GenericFaceCore.face k M n 0 (readPacked k M n 0 g) j w x) := by
  cases j using Fin.cases with
  | zero =>
    simp only [face_zero]
    exact (f.map_smul (w 0) (g (GenericRaw.pack k M n (Fin.tail w) x))).symm
  | succ j =>
    cases j using Fin.lastCases with
    | last => simp only [face_back, back, readPacked, LinearMap.comp_apply]
    | cast j => simp only [face_adjacent, adjacent, readPacked, LinearMap.comp_apply]

theorem coface_post (n : ℕ) (f : N.M →ₗ[R] T.M) (g : RowAt k M N n 0) :
    coface k R M (N:=T) n 0 ((atZero k (M:=N) (N:=T) f).comp g) =
      (atZero k (M:=N) (N:=T) f).comp (coface k R M (N:=N) n 0 g) := by
  apply ext_packed k R M (stage k T 0) (n+1)
  intro w x
  change readPacked k M (n+1) 0 (coface k R M (N:=T) n 0 ((atZero k f).comp g)) w x =
    atZero k (M:=N) (N:=T) f (readPacked k M (n+1) 0 (coface k R M (N:=N) n 0 g) w x)
  rw [coface_face_sum, coface_face_sum, map_neg, map_sum]
  simp only [map_smul, post_face]

/-- The original subject term map passes through the actual packed
source tensor, not a different choice of tensor identification. -/
theorem atStage_pack (f : M.M →ₗ[R] N.M) (n : ℕ) (w : Fin n → R) (x : stage k M 0) :
    atStage k (M:=M) (N:=N) n f (GenericRaw.pack k M n w x) = GenericRaw.pack k N n w (f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change transition k (M:=M) (N:=N) n (atStage k n f)
        (letter k (w 0) ⊗ₜ[k] GenericRaw.pack k M n (Fin.tail w) x) =
      letter k (w 0) ⊗ₜ[k] GenericRaw.pack k N n (Fin.tail w) (f x)
    rw [transition_pure, ih]

private theorem pre_face (n : ℕ) (f : M.M →ₗ[R] N.M) (g : RowAt k N T n 0)
    (j : Fin (n+2)) (w : Fin (n+1) → R) (x : stage k M 0) :
    GenericFaceCore.face k M n 0 (readPacked k M n 0 (g.comp (atStage k (M:=M) (N:=N) n f))) j w x =
      GenericFaceCore.face k N n 0 (readPacked k N n 0 g) j w (f x) := by
  cases j using Fin.cases with
  | zero =>
    simp only [face_zero]
    change StalkStages.acts k T 0 (w 0)
        (g (atStage k (M:=M) (N:=N) n f (GenericRaw.pack k M n (Fin.tail w) x))) =
      StalkStages.acts k T 0 (w 0) (g (GenericRaw.pack k N n (Fin.tail w) (f x)))
    rw [atStage_pack]
  | succ j =>
    cases j using Fin.lastCases with
    | last =>
      simp only [face_back, back, readPacked, LinearMap.comp_apply, atStage_pack]
      exact congrArg (fun y : stage k N 0 => g (GenericRaw.pack k N n (Fin.init w) y))
        (f.map_smul (w (Fin.last n)) x)
    | cast j => simp only [face_adjacent, adjacent, readPacked, LinearMap.comp_apply, atStage_pack]

theorem coface_pre (n : ℕ) (f : M.M →ₗ[R] N.M) (g : RowAt k N T n 0) :
    coface k R M (N:=T) n 0 (g.comp (atStage k (M:=M) (N:=N) n f)) =
      (coface k R N (N:=T) n 0 g).comp (atStage k (M:=M) (N:=N) (n+1) f) := by
  apply ext_packed k R M (stage k T 0) (n+1)
  intro w x
  change readPacked k M (n+1) 0 (coface k R M (N:=T) n 0 (g.comp (atStage k n f))) w x =
    coface k R N (N:=T) n 0 g (atStage k (M:=M) (N:=N) (n+1) f (GenericRaw.pack k M (n+1) w x))
  rw [atStage_pack]
  change readPacked k M (n+1) 0 (coface k R M (N:=T) n 0 (g.comp (atStage k n f))) w x =
    readPacked k N (n+1) 0 (coface k R N (N:=T) n 0 g) w (f x)
  rw [coface_face_sum, coface_face_sum]
  simp only [pre_face]

#print axioms coface_post
#print axioms atStage_pack
#print axioms coface_pre
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.CofaceNaturality
end
