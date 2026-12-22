import HigherReconstruction.DiagonalWalkActualInsertionTerm31

/-! Closure of the literal Lowen insertion under variation in its
inner block: on the actual Walk this is the composition of the two
original coefficient-slot linear maps. No Hochschild class law is used. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {p q j n : ℤ} {X Y A B D Z : S}
set_option maxHeartbeats 1370000
set_option synthInstance.maxHeartbeats 148000

theorem insertionNative_slotMiddleLinear31
    {f : TermsAt L (p+1)} {g : TermsAt L (q+1)} (hf : Multilinear f) (hg : Multilinear g)
    (v : Walk L D Z) (c : Walk L B D) (t : Walk L Y A) (w : Walk L X Y)
    (h : v.deg+(c.deg+(j-1+t.deg))+w.deg+(p+q+1)=n) :
    ∃ U : (L.hom A B).X j →ₗ[k] (L.hom X Z).X n, ∀ a,
      insertionTerm31 f g v (c.append (.cons a t)) w
        (by rw [deg_append,deg_cons];exact h)=U a := by
  let d := c.deg+(j-1+t.deg)+(q+1)
  have he : c.deg+(j-1+t.deg)+(q+1)=d := rfl
  have hs : v.deg+(d-1+w.deg)+(p+1)=n := by dsimp [d];omega
  obtain ⟨G,hG⟩ := hg (p:=j) (n:=d) c t he
  obtain ⟨H,hH⟩ := hf (p:=d) (n:=n) v w hs
  refine ⟨H.comp G,?_⟩
  intro a
  let u := c.append (.cons a t)
  have e : u.deg+(q+1)=d := by dsimp [u,d];rw [deg_append,deg_cons]
  have e' : v.deg+u.deg+w.deg+(p+q+1)=n := by dsimp [u];rw [deg_append,deg_cons];exact h
  calc
    _ = Slot f v w hs (g u e) := (insertionSlot_regrade31 f g v u w e' e hs).symm
    _ = H (G a) := by
      change Slot f v w hs (Slot g c t he a)=H (G a)
      rw [hH,hG]
    _ = _ := rfl

#print axioms insertionNative_slotMiddleLinear31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
