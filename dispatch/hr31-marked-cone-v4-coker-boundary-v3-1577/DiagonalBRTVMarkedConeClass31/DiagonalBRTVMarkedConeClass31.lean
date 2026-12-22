import HigherReconstruction.DiagonalBRTVAdmit
import HigherReconstruction.DiagonalBRTVCarries

/-! A represented cone over a prescribed H⁰ arrow, not merely over some
arrow between object labels. Transport uses the given dg zigzag. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open DiagonalRight DiagonalTower DiagonalEnriched
open DiagonalClasses (cls_eq exacts onCycles onH onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w}
set_option maxHeartbeats 720000
set_option maxRecDepth 3600

namespace Table
variable {L M : Table.{u,v,w} k S} {X Y : S}

/-- A test cone whose first map represents exactly the given class. -/
def ConeOverClass31 (L : Table.{u,v,w} k S) {X Y : S}
    (f : L.Hom X Y 0) (Z : S) : Prop :=
  ∃ c : L.Test X Y Z, degreeZero c.f = f ∧ c.represents

theorem coneOverClass31_hasCone (f : L.ZMap X Y 0) (Z : S) :
    L.ConeOverClass31 (degreeZero f) Z ↔ HasCone f Z := by
  constructor
  · rintro ⟨c,hf,hc⟩
    have hb := (cls_eq f c.f).mp hf.symm
    obtain ⟨a,ha⟩ :=
      (boundary_at (D:=L.hom X Y) (n:=(-1 : ℤ)) (f.val-c.f.val)).mp hb
    have he : c.f.val + (show (L.hom X Y).X 0 from (L.hom X Y).d (-1) a) = f.val := by
      calc
        _ = c.f.val + (f.val - c.f.val) :=
          congrArg (fun w : (L.hom X Y).X 0 => c.f.val + w) ha
        _ = (f.val - c.f.val) + c.f.val := add_comm _ _
        _ = f.val := sub_add_cancel _ _
    exact ⟨c.move f a he,rfl,(c.move_iff f a he).mpr hc⟩
  · rintro ⟨c,rfl,hc⟩
    exact ⟨c,rfl,hc⟩

theorem Arrow.coneOverClass31 (F : L.Arrow M) (f : L.Hom X Y 0) (Z : S) :
    L.ConeOverClass31 f Z ↔ M.ConeOverClass31 (onH (F.f X Y) 0 f) Z := by
  obtain ⟨a,rfl⟩ := (exacts (L.hom X Y) 0).mkQ_surjective f
  rw [onH_cls]
  exact (coneOverClass31_hasCone a Z).trans
    ((F.has_cone a).trans (coneOverClass31_hasCone (onCycles (F.f X Y) 0 a) Z).symm)

theorem Path.coneOverClassEquiv31 (p : L.Path M) (X Y : S) :
    ∃ e : L.Hom X Y 0 ≃ₗ[k] M.Hom X Y 0,
      ∀ (Z : S) (f : L.Hom X Y 0),
        L.ConeOverClass31 f Z ↔ M.ConeOverClass31 (e f) Z := by
  induction p with
  | right F =>
    exact ⟨DiagonalClasses.iso (F.f X Y) (F.quasi X Y) 0,
      fun Z f => F.coneOverClass31 f Z⟩
  | symm _ ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨e.symm,fun Z f => ?_⟩
    have h := he Z (e.symm f)
    rw [e.apply_symm_apply] at h
    exact h.symm
  | trans _ _ ih jh =>
    obtain ⟨e,he⟩ := ih
    obtain ⟨g,hg⟩ := jh
    exact ⟨e.trans g,fun Z f => (he Z f).trans (hg Z (e f))⟩

theorem coneOverClass31_full {J : Type w} (obj : J → S)
    (onto : Function.Surjective obj) {X Y Z : J} (f : L.Hom (obj X) (obj Y) 0) :
    (L.full obj).ConeOverClass31 (X:=X) (Y:=Y) f Z ↔ L.ConeOverClass31 f (obj Z) := by
  constructor
  · rintro ⟨c,hf,hc⟩
    refine ⟨⟨c.f,c.i,c.h,c.dh⟩,hf,?_⟩
    intro T
    obtain ⟨t,rfl⟩ := onto T
    exact hc t
  · rintro ⟨c,hf,hc⟩
    exact ⟨⟨c.f,c.i,c.h,c.dh⟩,hf,fun t => hc (obj t)⟩

#print axioms coneOverClass31_hasCone
#print axioms Arrow.coneOverClass31
#print axioms Path.coneOverClassEquiv31
#print axioms coneOverClass31_full
end Table

namespace Route
variable {C D : Category.{u,v,w} k}

/-- On the original carried endpoints, the H⁰ comparison of the actual
route recognizes cones over the transported class. The same equivalence
works for every carried candidate cone object. A mere finite-label
restriction would not suffice to test the cone against all objects. -/
theorem coneOverClassEquiv31 (r : Route C D)
    {X Y : C.Obj} {U V : D.Obj} (hx : r.carries X U) (hy : r.carries Y V) :
    ∃ e : C.dg.Hom X Y 0 ≃ₗ[k] D.dg.Hom U V 0,
      ∀ {Z : C.Obj} {W : D.Obj} (_ : r.carries Z W) (f : C.dg.Hom X Y 0),
        C.dg.ConeOverClass31 f Z ↔ D.dg.ConeOverClass31 (e f) W := by
  let J := {z : C.Obj × D.Obj // r.carries z.1 z.2}
  let l : J → C.Obj := fun z => z.val.1
  let s : J → D.Obj := fun z => z.val.2
  have hl : Function.Surjective l := by
    intro x
    obtain ⟨y,h⟩ := r.total.1 x
    exact ⟨⟨(x,y),h⟩,rfl⟩
  have hs : Function.Surjective s := by
    intro y
    obtain ⟨x,h⟩ := r.total.2 y
    exact ⟨⟨(x,y),h⟩,rfl⟩
  let a : J := ⟨(X,U),hx⟩
  let b : J := ⟨(Y,V),hy⟩
  obtain ⟨e,he⟩ := (r.restrict l s (fun z => z.property)).coneOverClassEquiv31 a b
  refine ⟨e,?_⟩
  intro Z W hz f
  let c : J := ⟨(Z,W),hz⟩
  exact (Table.coneOverClass31_full (L:=C.dg) l hl (X:=a) (Y:=b) (Z:=c) f).symm.trans
    ((he c f).trans (Table.coneOverClass31_full (L:=D.dg) s hs (X:=a) (Y:=b) (Z:=c) (e f)))

#print axioms HigherReconstruction.PointRecovery.Morita.Route.coneOverClassEquiv31
end Route
end HigherReconstruction.PointRecovery.Morita
end
