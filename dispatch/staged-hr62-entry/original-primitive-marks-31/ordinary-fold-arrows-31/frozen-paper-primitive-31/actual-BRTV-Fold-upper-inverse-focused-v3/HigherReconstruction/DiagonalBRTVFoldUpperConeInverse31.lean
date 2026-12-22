import HigherReconstruction.DiagonalBRTVNativeKoszulFoldTotal31

/-! Component consequences of a contraction of a true signed upper
triangular cone. Its lower-left component is the same closed inverse;
the two diagonal components supply the two actual homotopies. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
universe u v w
variable {R : Type u} [CommRing R] {A : Type v} {B : Type w}
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

def foldUpperConeOperator31 (D_A : Module.End R A) (D_B : Module.End R B) (f : A →ₗ[R] B) :
    Module.End R (B × A) :=
  (D_B.comp (LinearMap.fst R B A) + f.comp (LinearMap.snd R B A)).prod
    ((-D_A).comp (LinearMap.snd R B A))

theorem foldUpperConeOperator_left31 (D_A : Module.End R A) (D_B : Module.End R B)
    (f : A →ₗ[R] B) (x : B) :
    foldUpperConeOperator31 D_A D_B f (x,0) = (D_B x,0) := by
  change (D_B x+f 0, -(D_A 0)) = (D_B x,0)
  rw [map_zero,map_zero,add_zero,neg_zero]

theorem foldUpperConeOperator_right31 (D_A : Module.End R A) (D_B : Module.End R B)
    (f : A →ₗ[R] B) (x : A) :
    foldUpperConeOperator31 D_A D_B f (0,x) = (f x,-D_A x) := by
  change (D_B 0+f x,-D_A x) = (f x,-D_A x)
  rw [map_zero,zero_add]

def foldUpperClosedInverse31 (H : Module.End R (B × A)) : B →ₗ[R] A :=
  (LinearMap.snd R B A).comp (H.comp (LinearMap.inl R B A))

def foldUpperHomotopyB31 (H : Module.End R (B × A)) : Module.End R B :=
  (LinearMap.fst R B A).comp (H.comp (LinearMap.inl R B A))

def foldUpperHomotopyA31 (H : Module.End R (B × A)) : Module.End R A :=
  -((LinearMap.snd R B A).comp (H.comp (LinearMap.inr R B A)))

variable (D_A : Module.End R A) (D_B : Module.End R B)
variable (f : A →ₗ[R] B) (H : Module.End R (B × A))
variable (hH : foldUpperConeOperator31 D_A D_B f * H + H * foldUpperConeOperator31 D_A D_B f = 1)

include hH

theorem foldUpperClosedInverse_closed31 :
    D_A.comp (foldUpperClosedInverse31 H) = (foldUpperClosedInverse31 H).comp D_B := by
  apply LinearMap.ext
  intro x
  have e := LinearMap.congr_fun hH (x,0)
  change foldUpperConeOperator31 D_A D_B f (H (x,0)) +
    H (foldUpperConeOperator31 D_A D_B f (x,0)) = (x,0) at e
  rw [foldUpperConeOperator_left31] at e
  have he := congrArg Prod.snd e
  change -D_A (H (x,0)).2 + (H (D_B x,0)).2 = 0 at he
  change D_A (H (x,0)).2 = (H (D_B x,0)).2
  have eq : (H (D_B x,0)).2 = (-D_A (H (x,0)).2 + (H (D_B x,0)).2) + D_A (H (x,0)).2 :=
    by abel
  rw [eq,he,zero_add]

theorem foldUpperClosedInverse_left31 :
    D_B * foldUpperHomotopyB31 H + foldUpperHomotopyB31 H * D_B =
      (1 : Module.End R B) - f.comp (foldUpperClosedInverse31 H) := by
  apply LinearMap.ext
  intro x
  have e := LinearMap.congr_fun hH (x,0)
  change foldUpperConeOperator31 D_A D_B f (H (x,0)) +
    H (foldUpperConeOperator31 D_A D_B f (x,0)) = (x,0) at e
  rw [foldUpperConeOperator_left31] at e
  have he := congrArg Prod.fst e
  change D_B (H (x,0)).1 + f (H (x,0)).2 + (H (D_B x,0)).1 = x at he
  change D_B (H (x,0)).1 + (H (D_B x,0)).1 = x - f (H (x,0)).2
  calc
    D_B (H (x,0)).1 + (H (D_B x,0)).1 =
        (D_B (H (x,0)).1 + f (H (x,0)).2 + (H (D_B x,0)).1) - f (H (x,0)).2 := by abel
    _ = x - f (H (x,0)).2 := congrArg (fun z => z - f (H (x,0)).2) he

theorem foldUpperClosedInverse_right31 :
    D_A * foldUpperHomotopyA31 H + foldUpperHomotopyA31 H * D_A =
      (1 : Module.End R A) - (foldUpperClosedInverse31 H).comp f := by
  apply LinearMap.ext
  intro x
  have e := LinearMap.congr_fun hH (0,x)
  change foldUpperConeOperator31 D_A D_B f (H (0,x)) +
    H (foldUpperConeOperator31 D_A D_B f (0,x)) = (0,x) at e
  rw [foldUpperConeOperator_right31] at e
  have hf : H (f x,-D_A x) = H (f x,0) - H (0,D_A x) := by
    rw [← map_sub]
    change H (f x,-D_A x) = H (f x-0,0-D_A x)
    rw [sub_zero,zero_sub]
  rw [hf] at e
  have he := congrArg Prod.snd e
  change -D_A (H (0,x)).2 + ((H (f x,0)).2-(H (0,D_A x)).2) = x at he
  change D_A (-(H (0,x)).2) + -((H (0,D_A x)).2) = x - (H (f x,0)).2
  rw [map_neg]
  calc
    -D_A (H (0,x)).2 + -((H (0,D_A x)).2) =
        (-D_A (H (0,x)).2 + ((H (f x,0)).2-(H (0,D_A x)).2)) - (H (f x,0)).2 := by abel
    _ = x - (H (f x,0)).2 := congrArg (fun z => z - (H (f x,0)).2) he

#print axioms foldUpperConeOperator_left31
#print axioms foldUpperConeOperator_right31
#print axioms foldUpperClosedInverse_closed31
#print axioms foldUpperClosedInverse_left31
#print axioms foldUpperClosedInverse_right31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
