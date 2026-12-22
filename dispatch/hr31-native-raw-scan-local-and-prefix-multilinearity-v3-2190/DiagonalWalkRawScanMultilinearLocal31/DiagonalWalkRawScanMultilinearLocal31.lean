import HigherReconstruction.DiagonalWalkRawDiff31

/-! Local single-slot checks for the native scan: varying the current
letter, and varying its next neighbor when they are contracted. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {r p q n : ℤ} {x y z d t : S}
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 125000

def Vary31 (k : Type u) [Field k] {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : V → W) : Prop :=
  ∃ F : V →ₗ[k] W, ∀ a, f a = F a

namespace Vary31
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable {f g : V → W}

theorem congr (hf : Vary31 k f) (e : ∀ a, f a = g a) : Vary31 k g := by
  obtain ⟨F,hF⟩ := hf
  exact ⟨F, fun a => (e a).symm.trans (hF a)⟩

theorem add (hf : Vary31 k f) (hg : Vary31 k g) : Vary31 k (fun a => f a + g a) := by
  obtain ⟨F,hF⟩ := hf
  obtain ⟨G,hG⟩ := hg
  exact ⟨F+G, fun a => congrArg₂ (·+·) (hF a) (hG a)⟩
end Vary31

theorem append_assoc31 {a b c d : S} (u : Walk L a b) (v : Walk L b c) (w : Walk L c d) :
    (w.append v).append u = w.append (v.append u) := by
  induction w with
  | nil => rfl
  | cons g w ih => simp only [append_cons,ih]

theorem insideVaryCurrent31 {f : TermsAt L r} (hf : Multilinear f)
    (v : Walk L y z) (u : Walk L x d) (h : v.deg+(p-1+u.deg)+r+1=n) :
    Vary31 k (fun a : (L.hom d y).X p => inside f v a u h) := by
  obtain ⟨M,hM⟩ := hf (p:=p+1) (n:=n) v u (by omega)
  refine ⟨-((rawTwistLM31 (k:=k) _ (v.deg+r)).comp (M.comp ((L.hom d y).d p))), fun a => ?_⟩
  unfold inside
  change -twist (v.deg+r) (Slot f v u _ ((L.hom d y).d p a)) =
    -(rawTwistLM31 (k:=k) _ (v.deg+r) (M ((L.hom d y).d p a)))
  rw [hM,rawTwistLM31_apply]

theorem collapseVaryCurrent31 {f : TermsAt L r} (hf : Multilinear f)
    (v : Walk L y z) (b : (L.hom t d).X q) (u : Walk L x t)
    (h : v.deg+(p-1+(q-1+u.deg))+r+1=n) :
    Vary31 k (fun a : (L.hom d y).X p => collapse f v a b u h) := by
  obtain ⟨M,hM⟩ := hf (p:=p+q) (n:=n) v u (by omega)
  refine ⟨(rawTwistLM31 (k:=k) _ (v.deg+r+(p-1))).comp (M.comp ((L.m (rfl : p+q=p+q)).flip b)),
    fun a => ?_⟩
  unfold collapse
  change twist (v.deg+r+(p-1)) (Slot f v u _ (L.m rfl a b)) =
    rawTwistLM31 (k:=k) _ (v.deg+r+(p-1)) (M (L.m rfl a b))
  rw [hM,rawTwistLM31_apply]

theorem collapseVaryNext31 {f : TermsAt L r} (hf : Multilinear f)
    (v : Walk L y z) (a : (L.hom d y).X p) (u : Walk L x t)
    (h : v.deg+(p-1+(q-1+u.deg))+r+1=n) :
    Vary31 k (fun b : (L.hom t d).X q => collapse f v a b u h) := by
  obtain ⟨M,hM⟩ := hf (p:=p+q) (n:=n) v u (by omega)
  refine ⟨(rawTwistLM31 (k:=k) _ (v.deg+r+(p-1))).comp (M.comp ((L.m (rfl : p+q=p+q)) a)),
    fun b => ?_⟩
  unfold collapse
  change twist (v.deg+r+(p-1)) (Slot f v u _ (L.m rfl a b)) =
    rawTwistLM31 (k:=k) _ (v.deg+r+(p-1)) (M (L.m rfl a b))
  rw [hM,rawTwistLM31_apply]

theorem followingVaryCurrent31 {f : TermsAt L r} (hf : Multilinear f)
    (v : Walk L y z) (u : Walk L x d) (h : v.deg+(p-1+u.deg)+r+1=n) :
    Vary31 k (fun a : (L.hom d y).X p => following f v a u h) := by
  cases u with
  | nil =>
      have he : v.deg+r+p=n := by rw [deg_nil] at h; omega
      refine ⟨-((rawTwistLM31 (k:=k) _ (v.deg+r)).comp ((L.m he) (f v rfl))), fun a => ?_⟩
      change following f v a (.nil x) h = _
      calc
        _ = finalFace f v a h := following_nil f v a h
        _ = _ := (congrArg Neg.neg (rawTwistLM31_apply (k:=k) _ _ _)).symm
  | cons b u =>
      exact (collapseVaryCurrent31 hf v b u h).congr (fun a => (following_cons f v a b u h).symm)

#print axioms append_assoc31
#print axioms insideVaryCurrent31
#print axioms collapseVaryCurrent31
#print axioms collapseVaryNext31
#print axioms followingVaryCurrent31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
