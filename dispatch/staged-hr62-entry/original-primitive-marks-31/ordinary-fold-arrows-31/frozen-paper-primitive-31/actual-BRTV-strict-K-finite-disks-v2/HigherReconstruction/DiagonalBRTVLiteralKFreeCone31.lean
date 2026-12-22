import HigherReconstruction.DiagonalBRTVBoundedNativeCone31
import HigherReconstruction.DiagonalBRTVNativeKoszulCategory31

/-! Construct actual K(P,F) ⊗ C on the scalar cone of the original
plain bounded P-complex C. This is not a cone of two given K-modules:
ε is constructed on the free K factor, and its real signed equations are
verified on the two cone slots. Taking C to be the original bounded
ordinary disk gives exactly the four free Koszul disk slots. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] (F : P k I) (C : BoundedCoh (P k I))
set_option maxRecDepth 4300

private theorem literalKFreeScalar_closed31 : delta 0 (F • idHom C) = 0 := by
  calc
    _ = F • delta 0 (idHom C) :=
      (differential (A:=C) (B:=C) 0).map_smul F (idHom C)
    _ = 0 := by rw [idHom_closed,smul_zero]

def literalKFreeConeBase31 : BoundedCoh (P k I) :=
  NativeCone31.cone (F • idHom C) (literalKFreeScalar_closed31 F C)

theorem literalKFreeCone_d31 (i : ℤ) (x : (literalKFreeConeBase31 F C).cochain.X i) :
    (literalKFreeConeBase31 F C).cochain.d i x =
      (C.cochain.d i x.1 + F • x.2,-C.cochain.d (i+1) x.2) := rfl

theorem literalKFreeCone_cast31 {i j : ℤ} (e : i=j)
    (x : (literalKFreeConeBase31 F C).cochain.X i) :
    castComponent (literalKFreeConeBase31 F C) e x =
      (castComponent C e x.1,castComponent C (congrArg (fun n : ℤ => n+1) e) x.2) := by
  cases e
  rfl

def literalKFreeHIndex31 (i : ℤ) : i = target i (-1)+1 := by
  rw [target_eq]
  omega

def literalKFreeConeH31 : Homogeneous (literalKFreeConeBase31 F C) (literalKFreeConeBase31 F C) (-1) :=
  fun i => (0 : (literalKFreeConeBase31 F C).cochain.X i →ₗ[P k I] C.cochain.X (target i (-1))).prod
    ((castComponent C (literalKFreeHIndex31 i)).comp (LinearMap.fst _ _ _))

theorem literalKFreeConeH_read31 (i : ℤ) (x : (literalKFreeConeBase31 F C).cochain.X i) :
    literalKFreeConeH31 F C i x = (0,castComponent C (literalKFreeHIndex31 i) x.1) := rfl

private theorem literalKFreeCast_self31 {i : ℤ} (e : i=i) (x : C.cochain.X i) :
    castComponent C e x = x := by
  cases e
  rfl

theorem literalKFreeConeH_sq31 : compose (literalKFreeConeH31 F C) (literalKFreeConeH31 F C) = 0 := by
  funext i
  apply LinearMap.ext
  intro x
  change compose (literalKFreeConeH31 F C) (literalKFreeConeH31 F C) i x = (0,0)
  simp only [compose_eval,literalKFreeConeH_read31,literalKFreeCone_cast31,map_zero]

theorem literalKFreeCone_dh31 :
    delta (-1) (literalKFreeConeH31 F C) = F • idHom (literalKFreeConeBase31 F C) := by
  funext i
  apply LinearMap.ext
  intro x
  change delta (-1) (literalKFreeConeH31 F C) i x = F • x
  have hsg : degreeSign (P k I) (-1) = -1 := by simp [degreeSign]
  rw [delta_eval,literalKFreeConeH_read31,literalKFreeCone_d31,literalKFreeCone_d31,
    literalKFreeConeH_read31,literalKFreeCone_cast31,literalKFreeCone_cast31,hsg,
    neg_one_smul,sub_neg_eq_add]
  apply Prod.ext
  · change castComponent C (postDegree i (-1))
        (C.cochain.d (target i (-1)) 0 + F • castComponent C (literalKFreeHIndex31 i) x.1) +
      castComponent C (preDegree i (-1)) 0 = F • x.1
    simp only [map_zero,zero_add,map_smul,castComponent_trans,add_zero]
    let e : i=i := (literalKFreeHIndex31 i).trans (postDegree i (-1))
    change F • castComponent C e x.1 = F • x.1
    exact congrArg (fun y : C.cochain.X i => F • y) (literalKFreeCast_self31 C e x.1)
  · change castComponent C (congrArg (fun n : ℤ => n+1) (postDegree i (-1)))
        (-C.cochain.d (target i (-1)+1) (castComponent C (literalKFreeHIndex31 i) x.1)) +
      castComponent C (congrArg (fun n : ℤ => n+1) (preDegree i (-1)))
        (castComponent C (literalKFreeHIndex31 (i+1)) (C.cochain.d i x.1 + F • x.2)) =
      F • x.2
    simp only [map_neg,castComponent_d,castComponent_trans]
    let e₁ : i+1=i+1 := (congrArg (fun n : ℤ => n+1) (literalKFreeHIndex31 i)).trans
      (congrArg (fun n : ℤ => n+1) (postDegree i (-1)))
    let e₂ : i+1=i+1 := (literalKFreeHIndex31 (i+1)).trans
      (congrArg (fun n : ℤ => n+1) (preDegree i (-1)))
    change -castComponent C e₁ (C.cochain.d i x.1) +
      castComponent C e₂ (C.cochain.d i x.1 + F • x.2) = F • x.2
    rw [literalKFreeCast_self31 C e₁ (C.cochain.d i x.1),
      literalKFreeCast_self31 C e₂ (C.cochain.d i x.1 + F • x.2),neg_add_cancel_left]

def literalKFreeCone31 : KoszulBounded31 F where
  base := literalKFreeConeBase31 F C
  action := ⟨literalKFreeConeH31 F C,literalKFreeConeH_sq31 F C,literalKFreeCone_dh31 F C⟩

#print axioms literalKFreeCone_d31
#print axioms literalKFreeConeH_read31
#print axioms literalKFreeConeH_sq31
#print axioms literalKFreeCone_dh31
#print axioms literalKFreeCone31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
