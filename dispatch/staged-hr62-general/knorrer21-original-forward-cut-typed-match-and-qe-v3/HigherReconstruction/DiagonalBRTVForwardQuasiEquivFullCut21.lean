import HigherReconstruction.DiagonalBRTVSlice

/-! A single forward quasi-equivalence restricts as a forward arrow
on two compatible full cuts; retain the original degree-zero arrows
and inverse-class equations in the smaller Match structure. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
universe u v w t
variable {k : Type u} [Field k]

namespace Table.Match
variable {S : Type w} {J : Type t} {L : Table.{u,v,w} k S}

def fullPullMatch21 (f : J → S) {x y : J} (m : L.Match (f x) (f y)) : (L.full f).Match x y :=
  ⟨m.f,m.g,m.gf,m.fg⟩

#print axioms fullPullMatch21
end Table.Match

namespace QuasiEquivalence
variable {C D : Category.{u,v,w} k}
variable (e : QuasiEquivalence C D) (P : C.Obj → Prop) (Q : D.Obj → Prop)
variable (h : ∀ x y, Nonempty (D.dg.Match (e.obj x) y) → (P x ↔ Q y))

def fullCutObj21 (x : Subtype P) : Subtype Q :=
  ⟨e.obj x.val,(h _ _ ⟨Table.Match.refl _ _⟩).mp x.property⟩

theorem fullCutDense21 (y : Subtype Q) :
    ∃ x : Subtype P, Nonempty ((Slice.cut D Q).dg.Match (fullCutObj21 e P Q h x) y) := by
  obtain ⟨x,hx⟩ := e.dense y.val
  let x₀ : Subtype P := ⟨x,(h x y.val hx).mpr y.property⟩
  obtain ⟨m⟩ := hx
  exact ⟨x₀,⟨Table.Match.fullPullMatch21 (fun Z : Subtype Q => Z.val) m⟩⟩

def fullCutQE21 : QuasiEquivalence (Slice.cut C P) (Slice.cut D Q) where
  obj := fullCutObj21 e P Q h
  arrow := e.toEmbedding.arrow.restrict (fun x : Subtype P => x.val)
  dense := fullCutDense21 e P Q h

#print axioms fullCutDense21
#print axioms fullCutQE21
end QuasiEquivalence
end HigherReconstruction.PointRecovery.Morita
end
