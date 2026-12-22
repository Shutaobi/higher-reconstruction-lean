import HigherReconstruction.DiagonalBRTVNativeKoszulBackAction31

/-! The indexed description of the strict Koszul action goes back to
the same graded action interface; the native d/h equations are retained. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (C : BoundedCoh (P k I))
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

structure KoszulIndexed31 (F : P k I) where
  h : ∀ i : ℤ, C.cochain.X (i+1) →ₗ[P k I] C.cochain.X i
  hsq : ∀ i x, h i (h (i+1) x) = 0
  dh : ∀ i x, C.cochain.d i (h i x) + h (i+1) (C.cochain.d (i+1) x) = F • x

variable (H : KoszulIndexed31 C F)

def koszulIndexedForward31 : Homogeneous C C (-1) := fun i =>
  (H.h (target i (-1))).comp
    (castComponent C (show i=target i (-1)+1 by rw [target_eq]; omega))

private theorem koszulIndexed_cast31 {i j : ℤ} (e : i=j) (x : C.cochain.X (i+1)) :
    H.h j (castComponent C (congrArg (fun n : ℤ => n+1) e) x) = castComponent C e (H.h i x) := by
  subst j
  rfl

theorem koszulIndexedForward_read31 (i : ℤ) (x : C.cochain.X (i+1)) :
    castComponent C (koszulBackDegree31 i) (koszulIndexedForward31 C H (i+1) x) = H.h i x := by
  let e : target (i+1) (-1)=i := koszulBackDegree31 i
  let r : i+1=target (i+1) (-1)+1 := by rw [e]
  change castComponent C e (H.h (target (i+1) (-1)) (castComponent C r x)) = H.h i x
  rw [← koszulIndexed_cast31 C H e,castComponent_trans]
  rfl

private theorem koszulIndexed_cast_injective31 {i j : ℤ} (e : i=j) :
    Function.Injective (castComponent C e) := by
  subst j
  exact fun _ _ h => h

theorem koszulIndexedForward_square31 :
    compose (koszulIndexedForward31 C H) (koszulIndexedForward31 C H) = 0 := by
  funext i
  apply LinearMap.ext
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, i=j+1+1 := ⟨i-2,by omega⟩
  intro x
  let g := koszulIndexedForward31 C H
  let a : target (j+1+1) (-1)=j+1 := koszulBackDegree31 (j+1)
  let b : target (j+1) (-1)=j := koszulBackDegree31 j
  let e : target (j+1+1) (-2)=j := by rw [target_eq]; omega
  change compose g g (j+1+1) x = 0
  apply koszulIndexed_cast_injective31 C e
  rw [map_zero,compose_eval,castComponent_trans]
  have hc := homogeneous_cast g a (g (j+1+1) x)
  have ht : castComponent C b (g (j+1) (castComponent C a (g (j+1+1) x))) = 0 := by
    rw [koszulIndexedForward_read31 C H j,koszulIndexedForward_read31 C H (j+1)]
    exact H.hsq j x
  have hct := congrArg (castComponent C b) hc
  rw [castComponent_trans] at hct
  exact hct.symm.trans ht

theorem koszulIndexedForward_d31 :
    (show Homogeneous C C 0 from delta (-1) (koszulIndexedForward31 C H)) = F • idHom C := by
  funext i
  apply LinearMap.ext
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, i=j+1 := ⟨i-1,by omega⟩
  intro x
  let g := koszulIndexedForward31 C H
  change (show C.cochain.X (j+1) from delta (-1) g (j+1) x) = F • x
  have h₀ : castComponent C (postDegree (j+1) (-1)) (C.cochain.d (target (j+1) (-1)) (g (j+1) x)) =
      C.cochain.d j (H.h j x) :=
    (castComponent_d C (koszulBackDegree31 j) (g (j+1) x)).symm.trans
      (congrArg (C.cochain.d j) (koszulIndexedForward_read31 C H j x))
  have h₁ : castComponent C (preDegree (j+1) (-1)) (g (j+1+1) (C.cochain.d (j+1) x)) =
      H.h (j+1) (C.cochain.d (j+1) x) := koszulIndexedForward_read31 C H (j+1) _
  have sgn : degreeSign (P k I) (-1) = (-1:P k I) := rfl
  rw [delta_eval,sgn,neg_smul,one_smul,sub_neg_eq_add,h₀,h₁]
  exact H.dh j x

def koszulAction_of_indexed31 : Fibre.KoszulGradedAction31 C F :=
  ⟨koszulIndexedForward31 C H,koszulIndexedForward_square31 C H,koszulIndexedForward_d31 C H⟩

#print axioms koszulIndexedForward_read31
#print axioms koszulIndexedForward_square31
#print axioms koszulIndexedForward_d31
#print axioms koszulAction_of_indexed31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
