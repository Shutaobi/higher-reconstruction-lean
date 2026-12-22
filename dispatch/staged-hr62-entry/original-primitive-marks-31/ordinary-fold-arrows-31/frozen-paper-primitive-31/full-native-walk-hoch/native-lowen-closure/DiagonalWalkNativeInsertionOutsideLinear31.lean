import HigherReconstruction.DiagonalWalkNativeStructureOuterPrefix31

/-! Variation in a literal Lowen insertion outside the inserted
block is the native coefficient-slot linear map of its outer cochain,
after rebracketing the same original word. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {p q j n : ℤ} {X Y A B D Z : S}
set_option maxHeartbeats 1410000
set_option synthInstance.maxHeartbeats 150000

theorem insertionNative_slotPrefixLinear31
    {f : TermsAt L (p+1)} (g : TermsAt L (q+1)) (hf : Multilinear f)
    (c : Walk L B Z) (t : Walk L D A) (u : Walk L Y D) (w : Walk L X Y)
    (h : c.deg+(j-1+t.deg)+u.deg+w.deg+(p+q+1)=n) :
    ∃ U : (L.hom A B).X j →ₗ[k] (L.hom X Z).X n, ∀ a,
      insertionTerm31 f g (c.append (.cons a t)) u w
        (by rw [deg_append,deg_cons];exact h)=U a := by
  let tail := t.append (.cons (g u rfl) w)
  have ht : c.deg+(j-1+tail.deg)+(p+1)=n := by
    dsimp [tail]
    rw [deg_append,deg_cons]
    omega
  obtain ⟨U,hU⟩ := hf (p:=j) (n:=n) c tail ht
  refine ⟨U,?_⟩
  intro a
  let m := g u rfl
  have e : (c.append (.cons a t)).append (.cons m w)=c.append (.cons a tail) :=
    nativeWalk_append_assoc31 c (.cons a t) (.cons m w)
  exact (term_congr f e).trans (hU a)

theorem insertionNative_slotSuffixLinear31
    {f : TermsAt L (p+1)} (g : TermsAt L (q+1)) (hf : Multilinear f)
    (v : Walk L D Z) (u : Walk L Y D) (c : Walk L B Y) (t : Walk L X A)
    (h : v.deg+u.deg+(c.deg+(j-1+t.deg))+(p+q+1)=n) :
    ∃ U : (L.hom A B).X j →ₗ[k] (L.hom X Z).X n, ∀ a,
      insertionTerm31 f g v u (c.append (.cons a t))
        (by rw [deg_append,deg_cons];exact h)=U a := by
  let pre := v.append (.cons (g u rfl) c)
  have ht : pre.deg+(j-1+t.deg)+(p+1)=n := by
    dsimp [pre]
    rw [deg_append,deg_cons]
    omega
  obtain ⟨U,hU⟩ := hf (p:=j) (n:=n) pre t ht
  refine ⟨U,?_⟩
  intro a
  let m := g u rfl
  have e : v.append (.cons m (c.append (.cons a t)))=pre.append (.cons a t) :=
    (nativeWalk_append_assoc31 v (.cons m c) (.cons a t)).symm
  exact (term_congr f e).trans (hU a)

#print axioms insertionNative_slotPrefixLinear31
#print axioms insertionNative_slotSuffixLinear31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
