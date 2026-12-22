import HigherReconstruction.DiagonalRightAction

/-!
# Transport the right dg action along an actual degreewise chain isomorphism
-/
namespace HigherReconstruction.DiagonalRight
noncomputable section
open DiagonalTower DiagonalWeights
universe u v w
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,w} Λ} {M : ModuleR Q}
    {C : Q.Obj → Cochain.{u,v} Λ}

structure Transport (M : ModuleR Q) (C : Q.Obj → Cochain.{u,v} Λ) where
  e : ∀ X n, (C X).X n ≃ₗ[Λ] (M.c X).X n
  comm : ∀ X n x, (M.c X).d n (e X n x) = e X (n+1) ((C X).d n x)

namespace Transport
variable (A : Transport M C)

def act {X Y} (n q t : ℤ) (h : n+q=t) :
    (Q.arrows X Y).X q →ₗ[Λ] (C Y).X n →ₗ[Λ] (C X).X t where
  toFun f := (A.e X t).symm.toLinearMap.comp ((M.act n q t h f).comp (A.e Y n).toLinearMap)
  map_add' f g := LinearMap.ext fun x => by
    change (A.e X t).symm (M.act n q t h (f+g) (A.e Y n x)) = _
    rw [map_add,LinearMap.add_apply,map_add]
    rfl
  map_smul' a f := LinearMap.ext fun x => by
    change (A.e X t).symm (M.act n q t h (a • f) (A.e Y n x)) = _
    rw [map_smul,LinearMap.smul_apply,map_smul]
    rfl

theorem act_eval {X Y} (n q t : ℤ) (h : n+q=t) (f : (Q.arrows X Y).X q) (x : (C Y).X n) :
    A.e X t (A.act n q t h f x) = M.act n q t h f (A.e Y n x) :=
  (A.e X t).apply_symm_apply _

def module : ModuleR Q where
  c := C
  act := A.act
  unital X n x := (A.e X n).injective (by rw [act_eval,M.unital])
  assoc {X Y Z} n q r x g f := (A.e X _).injective (by rw [act_eval,act_eval,act_eval,M.assoc])
  leibniz {X Y} n q x f := (A.e X _).injective (by
    rw [← A.comm,act_eval,M.leibniz,map_add,twist_map,act_eval,act_eval,A.comm])

def forward : Natural A.module M where
  atObj X := ⟨fun n => (A.e X n).toLinearMap,A.comm X⟩
  natural _ _ _ _ _ _ := A.act_eval _ _ _ _ _ _

def back : Natural M A.module where
  atObj X := {
    app n := (A.e X n).symm.toLinearMap
    comm n x := (A.e X _).injective (by
      change A.e X _ ((C X).d n ((A.e X n).symm x)) = A.e X _ ((A.e X _).symm _)
      rw [← A.comm,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply])}
  natural {X Y} n q t h f x := (A.e X _).injective (by
    change A.e X t ((A.e X t).symm _) = A.e X t (A.act n q t h f ((A.e Y n).symm x))
    rw [act_eval,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply])

theorem back_iso : A.back.Iso := fun X n => (A.e X n).symm.bijective
theorem forward_iso : A.forward.Iso := fun X n => (A.e X n).bijective

#print axioms module
#print axioms back_iso
end Transport
end
end HigherReconstruction.DiagonalRight
