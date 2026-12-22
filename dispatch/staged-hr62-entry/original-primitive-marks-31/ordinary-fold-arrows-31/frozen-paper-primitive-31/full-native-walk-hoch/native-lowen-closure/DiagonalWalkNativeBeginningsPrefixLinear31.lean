import HigherReconstruction.DiagonalWalkNativeEndingsFixedRemainderLinear31
import HigherReconstruction.DiagonalWalkRawLinearFaces31

/-! A variable in the consumed native prefix remains a unique
slot after moving a fixed letter past it; the original Koszul
sign is applied as a linear map in that same coefficient. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {p q j n : ℤ} {X Y A B Z : S}
variable {f : TermsAt L (p+1)} {g : TermsAt L (q+1)}
set_option maxHeartbeats 1510000
set_option synthInstance.maxHeartbeats 157000

theorem nativeBeginnings_slotPrefixLinear31 (hf : Multilinear f)
    (c : Walk L B Z) (w : Walk L X Y) :
    ∀ (t : Walk L Y A) (h : c.deg+(j-1+t.deg)+w.deg+(p+q+1)=n),
    ∃ U : (L.hom A B).X j →ₗ[k] (L.hom X Z).X n, ∀ a,
      beginnings f g (c.append (.cons a t)) w (by rw [deg_append,deg_cons];exact h)=U a := by
  induction w with
  | nil =>
      intro t h
      have e : c.deg+(j-1+t.deg)+(Walk.nil (L:=L) X).deg+(Walk.nil (L:=L) X).deg+(p+q+1)=n := by
        rw [deg_nil] at h
        simp only [deg_nil]
        omega
      exact nativeEndings_slotPrefixLinear31 (g:=g) hf c t (.nil X) (.nil X) e
  | @cons Q Y i b w ih =>
      intro t h
      let t' := t.append (.cons b (.nil Q))
      have h' : c.deg+(j-1+t'.deg)+w.deg+(p+q+1)=n := by
        dsimp [t']
        rw [deg_append,deg_cons,deg_nil]
        rw [deg_cons] at h
        omega
      have h₀ : c.deg+(j-1+t.deg)+(Walk.nil (L:=L) Y).deg+(Walk.cons b w).deg+(p+q+1)=n := by
        rw [deg_nil];omega
      obtain ⟨F,hF⟩ := nativeEndings_slotPrefixLinear31 (g:=g) hf c t (.cons b w) (.nil Y) h₀
      obtain ⟨G,hG⟩ := ih t' h'
      let T := rawTwistLM31 (k:=k) ((L.hom X Z).X n) (q*(i-1))
      refine ⟨F+T.comp G,?_⟩
      intro a
      let v := c.append (.cons a t)
      have e : v.deg+(i-1+w.deg)+(p+q+1)=n := by
        dsimp [v]
        rw [deg_append,deg_cons]
        exact h
      have eq : v.append (.cons b (.nil Q))=c.append (.cons a t') :=
        nativeWalk_append_assoc31 c (.cons a t) (.cons b (.nil Q))
      have er : (c.append (.cons a t')).deg+w.deg+(p+q+1)=n := by
        rw [deg_append,deg_cons];exact h'
      have hRight : ∀ (e' : (v.append (.cons b (.nil Q))).deg+w.deg+(p+q+1)=n),
          beginnings f g (v.append (.cons b (.nil Q))) w e'=G a :=
        fun e' => (beginnings_prefix_eq31 f g w (h:=e') (h':=er) eq).trans (hG a)
      exact (beginnings_cons f g v b w e).trans
        (congrArg₂ (·+·) (hF a) ((congrArg (twist (q*(i-1))) (hRight _)).trans
          (rawTwistLM31_apply (k:=k) _ _ (G a)).symm))

#print axioms nativeBeginnings_slotPrefixLinear31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
