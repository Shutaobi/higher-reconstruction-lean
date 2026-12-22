import HigherReconstruction.DiagonalWalkRawScanMultilinearLocal31
import HigherReconstruction.DiagonalWalkLinear

/-! A variable already in the scanned prefix remains a single variable in
each subsequent native face. Reassociation identifies the actual words. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {r p q j n : ℤ} {x y z d t m a₀ : S}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000

namespace Vary31
variable {V W Z : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable [AddCommGroup Z] [Module k Z] {f : V → W}

theorem after (hf : Vary31 k f) (F : W →ₗ[k] Z) : Vary31 k (fun a => F (f a)) := by
  obtain ⟨M,hM⟩ := hf
  exact ⟨F.comp M,fun a => congrArg F (hM a)⟩
end Vary31

theorem termVaryPrefixAppend31 {f : TermsAt L r} (hf : Multilinear f)
    (v : Walk L y z) (u : Walk L t d) (w : Walk L x t)
    (h : (v.deg+(p-1+u.deg))+w.deg+r=n) :
    Vary31 k (fun a : (L.hom d y).X p =>
      f (n:=n) ((v.append (.cons a u)).append w) (by rw [deg_append,deg_append,deg_cons]; exact h)) := by
  have e : v.deg+(p-1+(u.append w).deg)+r=n := by rw [deg_append]; omega
  obtain ⟨M,hM⟩ := hf (p:=p) (n:=n) v (u.append w) e
  refine ⟨M,fun a => ?_⟩
  have hW : ((v.append (.cons a u)).append w) = v.append (.cons a (u.append w)) :=
    append_assoc31 w (.cons a u) v
  calc
    _ = Slot f v (u.append w) e a := term_congr f hW
    _ = _ := hM a

theorem insideVaryPrefix31 {f : TermsAt L r} (hf : Multilinear f)
    (v : Walk L y z) (u : Walk L t d) (b : (L.hom m t).X q) (w : Walk L x m)
    (h : (v.deg+(p-1+u.deg))+(q-1+w.deg)+r+1=n) :
    Vary31 k (fun a : (L.hom d y).X p =>
      inside (n:=n) f (v.append (.cons a u)) b w (by rw [deg_append,deg_cons]; exact h)) := by
  let s := v.deg+(p-1+u.deg)
  let w' := cons ((L.hom m t).d q b) w
  have h' : s+w'.deg+r=n := by rw [show w'.deg=q+1-1+w.deg from rfl]; dsimp [s]; omega
  let F := -(rawTwistLM31 (k:=k) ((L.hom x z).X n) (s+r))
  refine ((termVaryPrefixAppend31 hf v u w' h').after F).congr (fun a => ?_)
  have g : (v.append (.cons a u)).deg=s := by rw [deg_append,deg_cons]
  have h₁ : ((v.append (.cons a u)).append w').deg+r=n := by rw [deg_append,g]; exact h'
  change -rawTwistLM31 (k:=k) _ (s+r) (f ((v.append (.cons a u)).append w') h₁) = _
  rw [rawTwistLM31_apply]
  exact congrArg Neg.neg (congrArg₂ twist (congrArg (·+r) g.symm) rfl)

theorem collapseVaryPrefix31 {f : TermsAt L r} (hf : Multilinear f)
    (v : Walk L y z) (u : Walk L t d) (b : (L.hom m t).X q) (c : (L.hom a₀ m).X j)
    (w : Walk L x a₀) (h : (v.deg+(p-1+u.deg))+(q-1+(j-1+w.deg))+r+1=n) :
    Vary31 k (fun a : (L.hom d y).X p =>
      collapse (n:=n) f (v.append (.cons a u)) b c w (by rw [deg_append,deg_cons]; exact h)) := by
  let s := v.deg+(p-1+u.deg)
  let w' := cons (L.m (rfl : q+j=q+j) b c) w
  have h' : s+w'.deg+r=n := by rw [show w'.deg=q+j-1+w.deg from rfl]; dsimp [s]; omega
  let F := rawTwistLM31 (k:=k) ((L.hom x z).X n) (s+r+(q-1))
  refine ((termVaryPrefixAppend31 hf v u w' h').after F).congr (fun a => ?_)
  have g : (v.append (.cons a u)).deg=s := by rw [deg_append,deg_cons]
  have h₁ : ((v.append (.cons a u)).append w').deg+r=n := by rw [deg_append,g]; exact h'
  change rawTwistLM31 (k:=k) _ (s+r+(q-1)) (f ((v.append (.cons a u)).append w') h₁) = _
  rw [rawTwistLM31_apply]
  exact congrArg₂ twist (congrArg (fun d => d+r+(q-1)) g.symm) rfl

theorem finalVaryPrefix31 {f : TermsAt L r} (hf : Multilinear f)
    (v : Walk L y z) (u : Walk L t d) (b : (L.hom x t).X q)
    (h : (v.deg+(p-1+u.deg))+(q-1+0)+r+1=n) :
    Vary31 k (fun a : (L.hom d y).X p =>
      finalFace (n:=n) f (v.append (.cons a u)) b (by rw [deg_append,deg_cons]; exact h)) := by
  let s := v.deg+(p-1+u.deg)+r
  have e : s+q=n := by dsimp [s]; omega
  have ha : Vary31 k (fun a : (L.hom d y).X p => Slot f v u (rfl : v.deg+(p-1+u.deg)+r=s) a) :=
    hf (p:=p) (n:=s) v u rfl
  let F := -((rawTwistLM31 (k:=k) ((L.hom x z).X n) s).comp ((L.m e).flip b))
  refine (ha.after F).congr (fun a => ?_)
  have g : (v.append (.cons a u)).deg+r=s := by rw [deg_append,deg_cons]
  change -rawTwistLM31 (k:=k) _ s (L.m e (f (v.append (.cons a u)) g) b) = _
  rw [rawTwistLM31_apply]
  exact congrArg Neg.neg (congrArg₂ twist g.symm (mleft f (v.append (.cons a u)) b))

#print axioms termVaryPrefixAppend31
#print axioms insideVaryPrefix31
#print axioms collapseVaryPrefix31
#print axioms finalVaryPrefix31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
