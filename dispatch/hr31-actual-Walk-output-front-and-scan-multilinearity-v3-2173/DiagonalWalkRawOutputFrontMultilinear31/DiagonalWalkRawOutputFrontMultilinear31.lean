import HigherReconstruction.DiagonalWalkRawDiff31

/-! The output differential and first outer face really preserve
multilinearity on all native words. Their proofs keep fixed prefixes,
suffixes and degrees when varying a single letter. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {r p n s : ℤ} {x y z : S}
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 115000

def frontTerms31 (f : TermsAt L r) : TermsAt L (r+1) :=
  fun {_ _ _} a h => front f a (by omega)

def outputDTerms31 (f : TermsAt L r) : TermsAt L (r+1) :=
  fun {x y _} a h =>
    rawDiffTransportLM31 (L.hom x y) (by omega) ((L.hom x y).d (a.deg+r) (f a rfl))

theorem outputDTerms31_at (f : TermsAt L r) (a : Walk L x y) (h : a.deg+(r+1)=n)
    (g : a.deg+r=s) (e : s+1=n) :
    outputDTerms31 f a h = rawDiffTransportLM31 (L.hom x y) e ((L.hom x y).d s (f a g)) := by
  subst s
  rfl

theorem frontTerms31_at (f : TermsAt L r) (b : (L.hom y z).X p) (a : Walk L x y)
    (h : (cons b a).deg+(r+1)=n) (g : a.deg+r=s) (e : p+s=n) :
    frontTerms31 f (.cons b a) h = twist (r*(p-1)) (L.m e b (f a g)) := by
  subst s
  rfl

theorem outputDTerms31_multilinear {f : TermsAt L r} (hf : Multilinear f) :
    Multilinear (outputDTerms31 f) := by
  intro x y z d p n v u h
  let s := v.deg+(p-1+u.deg)+r
  have e : s+1=n := by dsimp [s]; omega
  let F := (rawDiffTransportLM31 (L.hom x z) e).comp ((L.hom x z).d s)
  obtain ⟨M,hM⟩ := hf (p:=p) (n:=s) v u rfl
  refine ⟨F.comp M, fun a => ?_⟩
  have g : (v.append (.cons a u)).deg+r=s := by rw [deg_append,deg_cons]
  have h' : (v.append (.cons a u)).deg+(r+1)=n := by rw [deg_append,deg_cons]; exact h
  change outputDTerms31 f (v.append (.cons a u)) h' = F (M a)
  calc
    _ = F (Slot f v u rfl a) := outputDTerms31_at f (v.append (.cons a u)) h' g e
    _ = _ := congrArg F (hM a)

theorem frontTerms31_multilinear {f : TermsAt L r} (hf : Multilinear f) :
    Multilinear (frontTerms31 f) := by
  intro x y z d p n v u h
  cases v with
  | nil =>
      have he : p+(u.deg+r)=n := by rw [deg_nil] at h; omega
      refine ⟨(rawTwistLM31 (k:=k) _ (r*(p-1))).comp ((L.m he).flip (f u rfl)), fun a => ?_⟩
      have h' : (cons a u).deg+(r+1)=n := by rw [deg_cons]; omega
      change frontTerms31 f (.cons a u) h' = _
      calc
        _ = twist (r*(p-1)) (L.m he a (f u rfl)) := frontTerms31_at f a u h' rfl he
        _ = _ := (rawTwistLM31_apply (k:=k) _ _ _).symm
  | cons b v =>
      rename_i q
      let s := v.deg+(p-1+u.deg)+r
      have he : q+s=n := by rw [deg_cons] at h; dsimp [s]; omega
      obtain ⟨M,hM⟩ := hf (p:=p) (n:=s) v u rfl
      refine ⟨(rawTwistLM31 (k:=k) _ (r*(q-1))).comp (((L.m he) b).comp M), fun a => ?_⟩
      have g : (v.append (.cons a u)).deg+r=s := by rw [deg_append,deg_cons]
      have h' : (cons b (v.append (.cons a u))).deg+(r+1)=n := by rw [deg_cons]; omega
      change frontTerms31 f (.cons b (v.append (.cons a u))) h' = _
      calc
        _ = twist (r*(q-1)) (L.m he b (Slot f v u rfl a)) :=
          frontTerms31_at f b (v.append (.cons a u)) h' g he
        _ = twist (r*(q-1)) (L.m he b (M a)) := by rw [hM a]
        _ = _ := (rawTwistLM31_apply (k:=k) _ _ _).symm

#print axioms outputDTerms31_at
#print axioms frontTerms31_at
#print axioms outputDTerms31_multilinear
#print axioms frontTerms31_multilinear
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
