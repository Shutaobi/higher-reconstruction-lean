import HigherReconstruction.DiagonalWalkNativeEndingsFixedRemainderLinear31

/-! The last native input-slot case for the ending scan. When the
scan first meets the varying arrow, that same arrow moves into
the actual inner block; all later steps use middle-slot linearity. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {p q j n : ℤ} {X Y A B D Z : S}
variable {f : TermsAt L (p+1)} {g : TermsAt L (q+1)}
set_option maxHeartbeats 1470000
set_option synthInstance.maxHeartbeats 154000

theorem nativeEndings_slotSuffixLinear31 (hf : Multilinear f) (hg : Multilinear g)
    (v : Walk L D Z) (c : Walk L B Y) (t : Walk L X A) :
    ∀ (u : Walk L Y D) (h : v.deg+u.deg+(c.deg+(j-1+t.deg))+(p+q+1)=n),
    ∃ U : (L.hom A B).X j →ₗ[k] (L.hom X Z).X n, ∀ a,
      endings f g v u (c.append (.cons a t)) (by rw [deg_append,deg_cons];exact h)=U a := by
  induction c with
  | nil =>
      intro u h
      have h0 : v.deg+u.deg+(j-1+t.deg)+(p+q+1)=n := by simpa only [deg_nil,zero_add] using h
      have h' : v.deg+(u.deg+(j-1+(Walk.nil (L:=L) A).deg))+t.deg+(p+q+1)=n := by
        rw [deg_nil];omega
      obtain ⟨F,hF⟩ := insertionNative_slotSuffixLinear31 g hf v u (.nil B) t h
      obtain ⟨G,hG⟩ := nativeEndings_slotMiddleLinear31 hf hg v u t (.nil A) h'
      refine ⟨F+G,?_⟩
      intro a
      exact (endings_cons f g v u a t h0).trans (congrArg₂ (·+·) (hF a) (hG a))
  | @cons Q Y i b c ih =>
      intro u h
      let u' := u.append (.cons b (.nil Q))
      have h' : v.deg+u'.deg+(c.deg+(j-1+t.deg))+(p+q+1)=n := by
        dsimp [u']
        rw [deg_append,deg_cons,deg_nil]
        rw [deg_cons] at h
        omega
      obtain ⟨F,hF⟩ := insertionNative_slotSuffixLinear31 g hf v u (.cons b c) t h
      obtain ⟨G,hG⟩ := ih u' h'
      refine ⟨F+G,?_⟩
      intro a
      let w := c.append (.cons a t)
      have e : v.deg+u.deg+(i-1+w.deg)+(p+q+1)=n := by
        dsimp [w]
        rw [deg_append,deg_cons]
        rw [deg_cons] at h
        omega
      exact (endings_cons f g v u b w e).trans (congrArg₂ (·+·) (hF a) (hG a))

#print axioms nativeEndings_slotSuffixLinear31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
