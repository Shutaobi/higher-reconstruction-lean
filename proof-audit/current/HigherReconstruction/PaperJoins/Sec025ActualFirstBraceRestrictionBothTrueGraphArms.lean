import HigherReconstruction.PaperJoins.Sec025ActualSoloBarUnsignedGroupsSignedLie

/-! The restriction of the signed first brace to either full arm. Prefix,
inserted word and suffix are walks at their given objects. In particular an
empty inserted word is evaluated at the same vertex.  The only reindexing
below is equality of the homogeneous degree of a mapped inserted word. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v s t
variable {k : Type u} [Field k] {S : Type s} {T : Type t}
  {L : Table.{u,v,s} k S} {M : Table.{u,v,t} k T} {F : L.Embedding M}
  {p q n : ℤ} {x y a z : S}
  {f : TermsAt L (p+1)} {g : TermsAt L (q+1)}
  {f' : TermsAt M (p+1)} {g' : TermsAt M (q+1)}

private theorem slotSameOutputIndex25 {P : ℤ} (v : Walk L a z) (i : Walk L y a)
    (s : Walk L x y) (d : i.deg+(q+1)=P) (e : v.deg+(P-1+s.deg)+(p+1)=n)
    (e' : v.deg+((i.deg+(q+1))-1+s.deg)+(p+1)=n) :
    Slot f v s e (g i d) = Slot f v s e' (g i rfl) := by
  subst P
  rfl

/-- A single insertion. Its middle may be empty, with its two object indices
then forced equal. This is a consequence of the original Fits.slot. -/
private theorem literalBraceSite25 (hf : Fits F f f') (hg : Fits F g g')
    (v : Walk L a z) (i : Walk L y a) (s : Walk L x y)
    (h : v.deg+i.deg+s.deg+(p+q+1)=n) :
    F.push x z n (Slot f v s (p:=i.deg+(q+1)) (by omega) (g i rfl)) =
      Slot f' (v.map F) (s.map F) (p:=(i.map F).deg+(q+1))
        (by simp only [deg_map]; omega) (g' (i.map F) rfl) := by
  have d : (i.map F).deg + (q+1) = i.deg+(q+1) := by rw [deg_map]
  have e : (v.map F).deg + ((i.deg+(q+1))-1+(s.map F).deg) + (p+1) = n := by
    simp only [deg_map]; omega
  calc
    _ = Slot f' (v.map F) (s.map F) e (F.push y a (i.deg+(q+1)) (g i rfl)) :=
      hf.slot (p:=i.deg+(q+1)) v s (by omega) (g i rfl)
    _ = Slot f' (v.map F) (s.map F) e (g' (i.map F) d) :=
      congrArg (Slot f' (v.map F) (s.map F) e) (hg i rfl)
    _ = _ := slotSameOutputIndex25 (f:=f') (g:=g') (v.map F) (i.map F) (s.map F) d e _

private theorem literalBraceEnds25 (hf : Fits F f f') (hg : Fits F g g')
    (v : Walk L a z) (s : Walk L x y) : ∀ (i : Walk L y a)
    (h : v.deg+i.deg+s.deg+(p+q+1)=n),
    F.push x z n (endings f g v i s h) =
      endings f' g' (v.map F) (i.map F) (s.map F) (by simpa only [deg_map] using h) := by
  induction s with
  | nil =>
    intro i h
    simpa only [map_nil,endings_nil] using literalBraceSite25 hf hg v i (.nil _) h
  | @cons c d r b s ih =>
    intro i h
    simp only [map_cons,endings_cons,map_add]
    apply congrArg₂ (·+·)
    · simpa only [map_cons] using literalBraceSite25 hf hg v i (.cons b s) h
    · have hh : v.deg+(i.append (.cons b (.nil _))).deg+s.deg+(p+q+1)=n := by
        simp only [deg_append,deg_cons,deg_nil,add_zero] at h ⊢
        omega
      simpa only [map_append,map_cons,map_nil] using ih (i.append (.cons b (.nil _))) hh

private theorem literalBraceStarts25 (hf : Fits F f f') (hg : Fits F g g') (s : Walk L x y) :
    ∀ (v : Walk L y z) (h : v.deg+s.deg+(p+q+1)=n),
    F.push x z n (beginnings f g v s h) =
      beginnings f' g' (v.map F) (s.map F) (by simpa only [deg_map] using h) := by
  induction s with
  | nil =>
    intro v h
    have hh : v.deg+0+0+(p+q+1)=n := by
      simp only [deg_nil,add_zero] at h ⊢
      exact h
    simpa only [map_nil,beginnings_nil] using literalBraceEnds25 hf hg v (.nil _) (.nil _) hh
  | @cons c d r b s ih =>
    intro v h
    simp only [map_cons,beginnings_cons,map_add,twist_map]
    apply congrArg₂ (·+·)
    · have hh : v.deg+0+(cons b s).deg+(p+q+1)=n := by simpa only [add_zero] using h
      simpa only [map_nil,map_cons] using literalBraceEnds25 hf hg v (.cons b s) (.nil _) hh
    · apply congrArg (twist (q*(r-1)))
      have hh : (v.append (.cons b (.nil _))).deg+s.deg+(p+q+1)=n := by
        simp only [deg_append,deg_cons,deg_nil,add_zero] at h ⊢
        omega
      simpa only [map_append,map_cons,map_nil] using ih (v.append (.cons b (.nil _))) hh

theorem literalGraphFitsFirstBrace25 (hf : Fits F f f') (hg : Fits F g g') :
    Fits F (brace f g) (brace f' g') := by
  intro x y n w h
  exact literalBraceStarts25 hf hg w (.nil _) (by rw [deg_nil,zero_add]; exact h)

theorem literalGraphFitsFirstLie25 (hf : Fits F f f') (hg : Fits F g g') :
    Fits F (commutator f g) (commutator f' g') := by
  intro x y n w h
  change F.push x y n (brace f g w h-twist (p*q) (brace g f w (by omega))) =
    brace f' g' (w.map F) _-twist (p*q) (brace g' f' (w.map F) _)
  rw [map_sub,twist_map,literalGraphFitsFirstBrace25 hf hg w h,
    literalGraphFitsFirstBrace25 hg hf w (n:=n) (by omega)]

/-- Endpoints of BOTH inclusions are supplied by this same lemma via their
actual Total. The only given identity is the coefficients of the chosen
middle-graph commutator itself; there is no endpoint/arm compatibility input. -/
theorem exactGraphLieRepresentativeOnFullArm25 (hF : Total F)
    (c : Walk.Cycle M (p+1)) (d : Walk.Cycle M (q+1)) (e : Walk.Cycle M (p+q+1))
    (h : ∀ {x y : T} {n : ℤ} (w : Walk M x y) (v : w.deg+(p+q+1)=n),
      e.terms w v = commutator c.terms d.terms w v)
    {x y : S} {n : ℤ} (w : Walk L x y) (v : w.deg+(p+q+1)=n) :
    (Cycle.restrict hF e).terms w v =
      commutator (Cycle.restrict hF c).terms (Cycle.restrict hF d).terms w v := by
  apply (hF x y n).injective
  exact ((Cycle.restrict_eq hF e w v).trans (h (w.map F) (n:=n) (by rw [deg_map,v]))).trans
    (literalGraphFitsFirstLie25 (Cycle.restrict_eq hF c) (Cycle.restrict_eq hF d) w v).symm

#print axioms literalGraphFitsFirstLie25
#print axioms exactGraphLieRepresentativeOnFullArm25
end HigherReconstruction.PointRecovery.Morita.Table.Walk

namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open PointRecovery.Morita PointRecovery.Morita.Table Table.Walk
universe u v t
variable {k : Type u} [Field k] {A : Type v} {g : A → ℤ} {D : RawDG k g}
  {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
  {T : Type t} {M : Table.{u,max u v,t} k T} {F : (Table.single U).Embedding M}

theorem exactGraphLiePhysicalClassOnFullArm25 (hF : Total F) (p q : ℤ)
    (c : Walk.Cycle M (p+1)) (d : Walk.Cycle M (q+1)) (e : Walk.Cycle M (p+q+1))
    (h : ∀ {x y : T} {n : ℤ} (w : Walk M x y) (v : w.deg+(p+q+1)=n),
      e.terms w v = commutator c.terms d.terms w v) :
    D.bar.cls (p+q) (toBar N (Cycle.restrict hF e)) =
      D.bar.bracket p q (D.bar.cls p (toBar N (Cycle.restrict hF c)))
        (D.bar.cls q (toBar N (Cycle.restrict hF d))) := by
  exact congrArg ULift.down (originalSoloBarGerstenhaber25 N p q _ _ _
    (fun {_ _ _} w t => exactGraphLieRepresentativeOnFullArm25 hF c d e h w t))

#print axioms exactGraphLiePhysicalClassOnFullArm25
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
