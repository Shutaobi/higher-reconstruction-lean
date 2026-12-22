import HigherReconstruction.DiagonalEnhancementRestrict
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}


namespace Slice
variable {C D : Category.{u,v,w} k} {L M : Table.{u,v,w} k S}

def reindex (C : Category.{u,v,w} k) (m : S → C.Obj) : Category.{u,v,w} k :=
  ⟨S,C.dg.full m⟩

def cut (C : Category.{u,v,w} k) (P : C.Obj → Prop) : Category.{u,v,w} k :=
  reindex C (fun x : Subtype P => x.val)

def cover (C : Category.{u,v,w} k) (m : S → C.Obj) (e : Function.Surjective m) :
    QuasiEquivalence (reindex C m) C where
  obj := m
  arrow := Table.identity _
  dense y := by
    obtain ⟨x,rfl⟩ := e y
    exact ⟨x,⟨Table.Match.refl _ _⟩⟩

theorem path (h : L.Path M) :
    Nonempty (Route (Category.mk S L) (Category.mk S M)) := by
  induction h with
  | @right A B F =>
    exact ⟨.forward ⟨⟨id,F⟩,fun y => ⟨y,⟨Table.Match.refl _ y⟩⟩⟩⟩
  | symm _ ih => exact ⟨ih.some.symm⟩
  | trans _ _ ih jh => exact ⟨ih.some.trans jh.some⟩

/-- Restrict a specified dg equivalence to replete families. We use all
compatible object pairs as a common label set; the induced dg maps at
the two ends are genuine quasi-equivalences, not just a bijection on
isomorphism classes. -/
theorem restrict (r : Route C D) (P : C.Obj → Prop) (Q : D.Obj → Prop)
    (h : ∀ x y, r.carries x y → (P x ↔ Q y)) :
    Nonempty (Route (cut C P) (cut D Q)) := by
  let J := {v : Subtype P × Subtype Q // r.carries v.1.val v.2.val}
  let l : J → Subtype P := fun t => t.val.1
  let g : J → Subtype Q := fun t => t.val.2
  have hl : Function.Surjective l := by
    intro x
    obtain ⟨y,hy⟩ := r.total.1 x.val
    exact ⟨⟨(x,⟨y,(h _ _ hy).mp x.property⟩),hy⟩,rfl⟩
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := r.total.2 y.val
    exact ⟨⟨(⟨x,(h _ _ hx).mpr y.property⟩,y),hx⟩,rfl⟩
  have t := r.restrict (fun j => (l j).val) (fun j => (g j).val) (fun j => j.property)
  let a := cover (cut C P) l hl
  let b := cover (cut D Q) g hg
  exact ⟨(Route.forward a).symm.trans ((path t).some.trans (.forward b))⟩

#print axioms cover
#print axioms path
#print axioms restrict

end Slice
end HigherReconstruction.PointRecovery.Morita
end
