import HigherReconstruction.DiagonalAngularFaceParametricProduct

/-! Build a genuine CF factor from its dimension-correct actual edge
set, preserving all labels. There is just one zero-aerial case. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open Motion.Stokes.Configuration
open scoped Classical

structure CFActualFactorPacket31 (a m : ℕ) (S : Type) (u : S → Fin a × (Fin a ⊕ Fin m)) where
  factor : Factor a m
  axes : factor.Axis ≃ S
  edge : ∀ t, factor.edge t = u (axes t)

def cfActualFactorPacket31 {a m : ℕ} {S : Type} [Fintype S]
    (u : S → Fin a × (Fin a ⊕ Fin m))
    (hcount : Fintype.card S = 2*a+m-2) (live : 2 ≤ 2*a+m)
    (inj : Function.Injective u) (proper : ∀ e, (u e).2 ≠ .inl (u e).1) :
    CFActualFactorPacket31 a m S u := by
  cases a with
  | zero =>
    letI : IsEmpty S := ⟨fun e => Fin.elim0 (u e).1⟩
    have hz : Fintype.card S = 0 := by simp
    have hm : m=2 := by omega
    subst m
    refine ⟨Factor.ground,Fintype.equivOfCardEq ?_,?_⟩
    · simp [Factor.Axis]
    · intro t
      exact Fin.elim0 t
  | succ n =>
    let axis : Slot n m ≃ S := Fintype.equivOfCardEq (by rw [Angle.dimension,hcount])
    let G : Graph n m :=
      { src := fun e => (u (axis e)).1
        dst := fun e => (u (axis e)).2
        proper := fun e => proper (axis e)
        simple := fun _ _ h => axis.injective (inj h) }
    exact ⟨Factor.graph G,axis,fun _ => rfl⟩

#print axioms cfActualFactorPacket31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
