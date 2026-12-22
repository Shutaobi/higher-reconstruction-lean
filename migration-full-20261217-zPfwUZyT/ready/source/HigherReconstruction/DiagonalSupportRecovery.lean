import HigherReconstruction.DiagonalSupportCone
noncomputable section
namespace HigherReconstruction.PointRecovery
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA DiagonalRect
universe u
variable {A : Type u} [CommRing A] {p : Periodic A} {M N U V : Probe A p}
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
namespace Cones


def strict (f : U.space →ₗ[Periodic A] V.space)
    (h : ∀ n x, x ∈ U.obj.part n → f x ∈ V.obj.part n) : Ar U V 0 :=
  ⟨f,fun n x hx => by rw [add_zero]; exact h n x hx⟩

theorem closed {f : Ar U V 0} (h : ∀ x, V.obj.D (f.val x) = f.val (U.obj.D x)) :
    (H U V).d 0 f = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  rw [hom_apply,h]
  exact sub_self _

def split (i : Ar U V 0) (r : Ar V U 0)
    (hi : ∀ x, V.obj.D (i.val x) = i.val (U.obj.D x))
    (hr : ∀ x, U.obj.D (r.val x) = r.val (V.obj.D x))
    (h : ∀ x, r.val (i.val x) = x) : Retract U V where
  inn := i
  out := r
  di := closed hi
  do' := closed hr
  back := Subtype.ext (LinearMap.ext h)

namespace Even
variable (e : Even U)

def embed : Ar U e.double 0 :=
  strict (((-e.v).prod 0).prod ((LinearMap.id (R:=Periodic A) (M:=U.space)).prod 0))
    (fun n _ hx => ⟨⟨(U.obj.part n).neg_mem (e.grade _ _ hx),(U.obj.part _).zero_mem⟩,
      ⟨hx,(U.obj.part _).zero_mem⟩⟩)

def retract : Ar e.double U 0 :=
  strict ((LinearMap.fst _ U.space U.space).comp
    (LinearMap.snd _ (U.space × U.space) (U.space × U.space)))
    (fun _ _ hx => hx.2.1)

def recover (h : ∀ x, e.v (e.v x) = 0) : Retract U e.double := by
  apply split e.embed e.retract _ (fun x => (zero_add (U.obj.D x.2.1)).symm) (fun _ => rfl)
  intro x
  change ((U.obj.D (-e.v x),e.v (-e.v x) + -(U.obj.D 0)),
    ((0 : U.space),-e.v x) + (U.obj.D x,e.v x + -(U.obj.D 0))) =
      ((-e.v (U.obj.D x),(0:U.space)),(U.obj.D x,(0:U.space)))
  simp [h,e.comm]

theorem extract {K : Probe A p} (h : ∀ x, e.v (e.v x) = 0)
    (g : Generated K e.cone) : Generated K U :=
  .summand (e.recover h) (.extension e.link g g)

#print axioms recover
#print axioms extract
end Even
end Cones
end HigherReconstruction.PointRecovery
end
