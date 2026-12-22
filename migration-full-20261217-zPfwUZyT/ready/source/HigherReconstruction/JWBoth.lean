import HigherReconstruction.JWLinear

/-!
Both multiplications match the actual maps on localizations.
The proof needs no identification of R and k[[t]].
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Loc
open ResidueDual ResidueDual.Parameter
universe u
variable {k R D : Type u} [Field k] [CommRing R] [Ring D] [Algebra R D]
  [Algebra (O k) D] {ι : Type u} [Fintype ι] (b : Module.Basis ι (O k) D)
  {t : R} (e : algebraMap R D t = parameter k D)
set_option maxHeartbeats 450000
attribute [local instance 5] Cech.base

theorem commute (f : Module.End R D) (g : Module.End (O k) D)
    (h : ∀ x, f x = g x) (v : H t D) :
    equiv b e (onH t D f v) = onPrincipal g (equiv b e v) := by
  obtain ⟨n,x,rfl⟩ := rep t D v
  rw [onH_layer,equiv_layer,equiv_layer,slot_apply,h]

theorem lhs (a : D) (v : H t D) :
    equiv b e (onH t D (LinearMap.mulLeft R a) v) =
      Cech.left R a (equiv b e v) :=
  commute b e (LinearMap.mulLeft R a) (LinearMap.mulLeft (O k) a) (fun _ => rfl) v

theorem rhs (a : D) (v : H t D) :
    equiv b e (onH t D (LinearMap.mulRight R a) v) =
      Cech.right R a (equiv b e v) :=
  commute b e (LinearMap.mulRight R a) (LinearMap.mulRight (O k) a) (fun _ => rfl) v

theorem bilateral (a c : D) (v : H t D) :
    equiv b e (onH t D ((LinearMap.mulLeft R a).comp (LinearMap.mulRight R c)) v) =
      Cech.left R a (Cech.right R c (equiv b e v)) := by
  obtain ⟨n,x,rfl⟩ := rep t D v
  rw [onH_layer,equiv_layer,equiv_layer]
  change _ = onPrincipal (LinearMap.mulLeft (O k) a)
    (onPrincipal (LinearMap.mulRight (O k) c) (slot (k:=k) n x))
  rw [slot_apply,slot_apply]
  rfl

#print axioms commute
#print axioms lhs
#print axioms rhs
#print axioms bilateral
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport.Loc
