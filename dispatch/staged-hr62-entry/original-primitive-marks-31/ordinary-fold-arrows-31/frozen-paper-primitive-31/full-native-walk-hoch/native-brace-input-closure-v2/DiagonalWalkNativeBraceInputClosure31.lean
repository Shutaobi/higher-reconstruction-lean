import HigherReconstruction.DiagonalWalkNativeBeginningsPrefixLinear31
import HigherReconstruction.DiagonalWalkNativeEndingsSuffixLinear31

/-! A variable remaining in the original suffix contributes through
the real ending scan and once moves to the original prefix. This
is closure under every slot of the full untruncated bracket. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {p q j n : ℤ} {X Y A B : S}
variable {f : TermsAt L (p+1)} {g : TermsAt L (q+1)}
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 159000

theorem nativeBeginnings_slotSuffixLinear31 (hf : Multilinear f) (hg : Multilinear g)
    (c : Walk L B Y) (t : Walk L X A) :
    ∀ {Z : S} (v : Walk L Y Z) (h : v.deg+(c.deg+(j-1+t.deg))+(p+q+1)=n),
    ∃ U : (L.hom A B).X j →ₗ[k] (L.hom X Z).X n, ∀ a,
      beginnings f g v (c.append (.cons a t)) (by rw [deg_append,deg_cons];exact h)=U a := by
  induction c with
  | nil =>
      intro Z v h
      have h' : v.deg+(j-1+(Walk.nil (L:=L) A).deg)+t.deg+(p+q+1)=n := by
        simp only [deg_nil,zero_add] at h ⊢
        omega
      have h₀ : v.deg+(Walk.nil (L:=L) B).deg+((Walk.nil (L:=L) B).deg+(j-1+t.deg))+(p+q+1)=n := by
        simpa only [deg_nil,zero_add,add_zero] using h
      obtain ⟨F,hF⟩ := nativeEndings_slotSuffixLinear31 hf hg v (.nil B) t (.nil B) h₀
      obtain ⟨G,hG⟩ := nativeBeginnings_slotPrefixLinear31 (g:=g) hf v t (.nil A) h'
      let T := rawTwistLM31 (k:=k) ((L.hom X Z).X n) (q*(j-1))
      refine ⟨F+T.comp G,?_⟩
      intro a
      have e : v.deg+(j-1+t.deg)+(p+q+1)=n := by simpa only [deg_nil,zero_add] using h
      exact (beginnings_cons f g v a t e).trans
        (congrArg₂ (·+·) (hF a) ((congrArg (twist (q*(j-1))) (hG a)).trans
          (rawTwistLM31_apply (k:=k) _ _ (G a)).symm))
  | @cons Q Y i b c ih =>
      intro Z v h
      let v' := v.append (.cons b (.nil Q))
      have h' : v'.deg+(c.deg+(j-1+t.deg))+(p+q+1)=n := by
        dsimp [v']
        rw [deg_append,deg_cons,deg_nil]
        rw [deg_cons] at h
        omega
      have h₀ : v.deg+(Walk.nil (L:=L) Y).deg+((Walk.cons b c).deg+(j-1+t.deg))+(p+q+1)=n := by
        rw [deg_nil];omega
      obtain ⟨F,hF⟩ := nativeEndings_slotSuffixLinear31 hf hg v (.cons b c) t (.nil Y) h₀
      obtain ⟨G,hG⟩ := ih v' h'
      let T := rawTwistLM31 (k:=k) ((L.hom X Z).X n) (q*(i-1))
      refine ⟨F+T.comp G,?_⟩
      intro a
      let w := c.append (.cons a t)
      have e : v.deg+(i-1+w.deg)+(p+q+1)=n := by
        dsimp [w]
        rw [deg_append,deg_cons]
        rw [deg_cons] at h
        omega
      exact (beginnings_cons f g v b w e).trans
        (congrArg₂ (·+·) (hF a) ((congrArg (twist (q*(i-1))) (hG a)).trans
          (rawTwistLM31_apply (k:=k) _ _ (G a)).symm))

theorem nativeBrace_slotClosed31 (hf : Multilinear f) (hg : Multilinear g) :
    Multilinear (brace f g) := by
  intro x y z d j n v u h
  have e : (Walk.nil (L:=L) z).deg+(v.deg+(j-1+u.deg))+(p+q+1)=n := by
    rw [deg_nil,zero_add];exact h
  exact nativeBeginnings_slotSuffixLinear31 hf hg v u (.nil z) e

theorem nativeCommutator_slotClosed31 (hf : Multilinear f) (hg : Multilinear g) :
    Multilinear (commutator f g) := by
  intro x y z d i n v u h
  have e : v.deg+(i-1+u.deg)+(q+p+1)=n := by omega
  have Hfg : Multilinear (brace f g) := by
    intro x y z d j n v u h
    exact nativeBrace_slotClosed31 hf hg v u h
  have Hgf : Multilinear (brace g f) := by
    intro x y z d j n v u h
    exact nativeBrace_slotClosed31 hg hf v u h
  obtain ⟨F,hF⟩ := Hfg (p:=i) (n:=n) v u h
  obtain ⟨G,hG⟩ := Hgf (p:=i) (n:=n) v u e
  let T := rawTwistLM31 (k:=k) ((L.hom x z).X n) (p*q)
  refine ⟨F-T.comp G,?_⟩
  intro a
  change Slot (brace f g) v u h a - twist (p*q) (Slot (brace g f) v u e a)=F a - T (G a)
  exact congrArg₂ (·-·) (hF a)
    ((congrArg (twist (p*q)) (hG a)).trans (rawTwistLM31_apply (k:=k) _ _ (G a)).symm)

#print axioms nativeBeginnings_slotSuffixLinear31
#print axioms nativeBrace_slotClosed31
#print axioms nativeCommutator_slotClosed31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
