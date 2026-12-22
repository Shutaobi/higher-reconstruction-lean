import HigherReconstruction.DiagonalBRTVHull
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 100000


open DiagonalTriangle
set_option maxRecDepth 3600

namespace Table.Karoubi
variable {L M : Table.{u,v,w} k S}

theorem full_iff (L : Table.{u,v,w} k S) {J : Type w} (l : J → S)
    (h : Function.Surjective l) : closed (L.full l) ↔ closed L := by
  constructor
  · intro t x
    obtain ⟨u,rfl⟩ := h x
    intro e he
    obtain ⟨v,i,p,hi,hp⟩ := t u e he
    exact ⟨l v,i,p,hi,hp⟩
  · intro t u e he
    obtain ⟨v,i,p,hi,hp⟩ := t (l u) e he
    obtain ⟨y,rfl⟩ := h v
    exact ⟨y,i,p,hi,hp⟩

theorem arrow_iff (F : L.Arrow M) : closed L ↔ closed M := by
  constructor
  · intro h x e he
    exact split_lift (L:=L) (M:=M) ⟨fun t => t,F⟩ h x e he
  · intro h x e he
    have ht : M.comp (zero_add 0) (onH (F.f x x) 0 e) (onH (F.f x x) 0 e) =
        onH (F.f x x) 0 e := by rw [← F.composition,he]
    obtain ⟨y,i,p,hi,hp⟩ := h x _ ht
    obtain ⟨a,rfl⟩ := (onH_bij _ (F.quasi y x) 0).surjective i
    obtain ⟨b,rfl⟩ := (onH_bij _ (F.quasi x y) 0).surjective p
    refine ⟨y,a,b,(onH_bij _ (F.quasi y y) 0).injective ?_,
      (onH_bij _ (F.quasi x x) 0).injective ?_⟩
    · rwa [F.composition,F.identity]
    · rwa [F.composition]

theorem path_iff (p : L.Path M) : closed L ↔ closed M := by
  induction p with
  | right F => exact arrow_iff F
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
#print axioms path_iff
end Table.Karoubi

namespace Route
open Table.Karoubi

theorem karoubi {C D : Category.{u,v,w} k} (r : Route C D) : closed C.dg ↔ closed D.dg := by
  let J := {a : C.Obj × D.Obj // r.carries a.1 a.2}
  let l : J → C.Obj := fun a => a.val.1
  let s : J → D.Obj := fun a => a.val.2
  have hl : Function.Surjective l := by
    intro x
    obtain ⟨y,h⟩ := r.total.1 x
    exact ⟨⟨(x,y),h⟩,rfl⟩
  have hs : Function.Surjective s := by
    intro y
    obtain ⟨x,h⟩ := r.total.2 y
    exact ⟨⟨(x,y),h⟩,rfl⟩
  exact (full_iff C.dg l hl).symm.trans
    ((path_iff (r.restrict l s (fun t => t.property))).trans (full_iff D.dg s hs))

#print axioms karoubi
end Route
end HigherReconstruction.PointRecovery.Morita
end
