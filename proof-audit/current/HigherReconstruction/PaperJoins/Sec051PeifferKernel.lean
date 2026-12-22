import HigherReconstruction.PeifferIdempotent

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace HigherReconstruction.IdempotentWords.OriginalCoefficientPC

private theorem op_at_zero {A D : Type*} [AddGroup A] [AddCommGroup D]
    (b : A →+ D →+ D) (v : D) : b 0 v = 0 := by
  calc
    b 0 v = (0 : D →+ D) v :=
      congrArg (fun f : D →+ D => f v) b.map_zero
    _ = 0 := rfl

private theorem op_at_sub {A D : Type*} [AddGroup A] [AddCommGroup D]
    (b : A →+ D →+ D) (a c : A) (v : D) :
    b (a - c) v = b a v - b c v := by
  calc
    b (a - c) v = (b a - b c) v :=
      congrArg (fun f : D →+ D => f v) (map_sub b a c)
    _ = _ := rfl

variable {k Λ : Type*} [Field k] [Ring Λ] [Algebra k Λ]
  (X : HigherReconstruction.IdempotentWords k Λ)

theorem idempotent_annihilates_original_kernel (u : LinearMap.ker X.bd) :
    X.fragment.extension.act.L X.e u.val = 0 ∧
    X.fragment.extension.act.R X.e u.val = 0 := by
  change X.fragment.quotientAction.L X.e u.val = 0 ∧
    X.fragment.quotientAction.R X.e u.val = 0
  have he : X.fragment.bd (X.π X.h) = X.e :=
    (X.fragment.bd_π X.h).trans X.dh
  have hu : X.fragment.bd u.val = 0 := u.property
  constructor
  · have h := X.fragment.peiffer (X.π X.h) u.val
    rw [he, hu] at h
    exact h.trans (op_at_zero X.fragment.quotientAction.R (X.π X.h))
  · have h := (X.fragment.peiffer u.val (X.π X.h)).symm
    rw [he, hu] at h
    exact h.trans (op_at_zero X.fragment.quotientAction.L (X.π X.h))

theorem complement_fixes_original_kernel (u : LinearMap.ker X.bd) :
    X.fragment.extension.act.L (1 - X.e) u.val = u.val ∧
    X.fragment.extension.act.R (1 - X.e) u.val = u.val := by
  obtain ⟨hl, hr⟩ := idempotent_annihilates_original_kernel (X := X) u
  constructor
  · calc
      X.fragment.extension.act.L (1 - X.e) u.val =
          X.fragment.extension.act.L 1 u.val - X.fragment.extension.act.L X.e u.val :=
        op_at_sub X.fragment.extension.act.L 1 X.e u.val
      _ = u.val := by rw [X.fragment.extension.leftOne, hl, sub_zero]
  · calc
      X.fragment.extension.act.R (1 - X.e) u.val =
          X.fragment.extension.act.R 1 u.val - X.fragment.extension.act.R X.e u.val :=
        op_at_sub X.fragment.extension.act.R 1 X.e u.val
      _ = u.val := by rw [X.fragment.extension.rightOne, hr, sub_zero]

#print axioms idempotent_annihilates_original_kernel
#print axioms complement_fixes_original_kernel

end HigherReconstruction.IdempotentWords.OriginalCoefficientPC
