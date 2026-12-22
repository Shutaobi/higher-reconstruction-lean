import HigherReconstruction.DiagonalWalkNativeInsertionMiddleLinear31
import HigherReconstruction.DiagonalWalkNativeInsertionOutsideLinear31
import HigherReconstruction.DiagonalWalkStrictBraceRestriction31

/-! Two of the three positions of an original variable slot for the
actual ending scan. During the scan a fixed letter is appended to
the middle; only the right bracket of the same Walk changes. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {p q j n : ℤ} {X Y A B D Z : S}
variable {f : TermsAt L (p+1)} {g : TermsAt L (q+1)}
set_option maxHeartbeats 1470000
set_option synthInstance.maxHeartbeats 154000

theorem nativeEndings_slotPrefixLinear31 (hf : Multilinear f)
    (c : Walk L B Z) (t : Walk L D A) (w : Walk L X Y) :
    ∀ (u : Walk L Y D) (h : c.deg+(j-1+t.deg)+u.deg+w.deg+(p+q+1)=n),
    ∃ U : (L.hom A B).X j →ₗ[k] (L.hom X Z).X n, ∀ a,
      endings f g (c.append (.cons a t)) u w (by rw [deg_append,deg_cons];exact h)=U a := by
  induction w with
  | nil =>
      intro u h
      exact insertionNative_slotPrefixLinear31 g hf c t u (.nil X) h
  | @cons Q Y i b w ih =>
      intro u h
      let u' := u.append (.cons b (.nil Q))
      have h' : c.deg+(j-1+t.deg)+u'.deg+w.deg+(p+q+1)=n := by
        dsimp [u']
        rw [deg_append,deg_cons,deg_nil]
        rw [deg_cons] at h
        omega
      obtain ⟨F,hF⟩ := insertionNative_slotPrefixLinear31 g hf c t u (.cons b w) h
      obtain ⟨G,hG⟩ := ih u' h'
      refine ⟨F+G,?_⟩
      intro a
      let v := c.append (.cons a t)
      have e : v.deg+u.deg+(i-1+w.deg)+(p+q+1)=n := by
        dsimp [v]
        rw [deg_append,deg_cons]
        exact h
      exact (endings_cons f g v u b w e).trans (congrArg₂ (·+·) (hF a) (hG a))

theorem nativeEndings_slotMiddleLinear31 (hf : Multilinear f) (hg : Multilinear g)
    (v : Walk L D Z) (c : Walk L B D) (w : Walk L X Y) :
    ∀ (t : Walk L Y A) (h : v.deg+(c.deg+(j-1+t.deg))+w.deg+(p+q+1)=n),
    ∃ U : (L.hom A B).X j →ₗ[k] (L.hom X Z).X n, ∀ a,
      endings f g v (c.append (.cons a t)) w (by rw [deg_append,deg_cons];exact h)=U a := by
  induction w with
  | nil =>
      intro t h
      exact insertionNative_slotMiddleLinear31 hf hg v c t (.nil X) h
  | @cons Q Y i b w ih =>
      intro t h
      let t' := t.append (.cons b (.nil Q))
      have h' : v.deg+(c.deg+(j-1+t'.deg))+w.deg+(p+q+1)=n := by
        dsimp [t']
        rw [deg_append,deg_cons,deg_nil]
        rw [deg_cons] at h
        omega
      obtain ⟨F,hF⟩ := insertionNative_slotMiddleLinear31 hf hg v c t (.cons b w) h
      obtain ⟨G,hG⟩ := ih t' h'
      refine ⟨F+G,?_⟩
      intro a
      let u := c.append (.cons a t)
      have e : v.deg+u.deg+(i-1+w.deg)+(p+q+1)=n := by
        dsimp [u]
        rw [deg_append,deg_cons]
        exact h
      have eq : u.append (.cons b (.nil Q))=c.append (.cons a t') :=
        nativeWalk_append_assoc31 c (.cons a t) (.cons b (.nil Q))
      have h2 : v.deg+(c.append (.cons a t')).deg+w.deg+(p+q+1)=n := by
        rw [deg_append,deg_cons];exact h'
      exact (endings_cons f g v u b w e).trans
        (congrArg₂ (·+·) (hF a) ((endings_middle_eq31 f g v w (h':=h2) eq).trans (hG a)))

#print axioms nativeEndings_slotPrefixLinear31
#print axioms nativeEndings_slotMiddleLinear31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
