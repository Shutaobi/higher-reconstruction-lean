import HigherReconstruction.DiagonalWalkRhsLinearity
import HigherReconstruction.DiagonalWalkRestrictDegree

/-! # The literal shifted Hochschild coboundary relation is an equivalence

On the same all-object walks, zero, addition and negation of witnesses
remain multilinear. The checked signed rhs laws apply on the very same
word and output degree. No ambient presentation is assumed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk

universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {r p n : ℤ} {x y : S}

set_option maxHeartbeats 750000

theorem multilinear_coeffZero : Multilinear (coeffZero (L:=L) (r:=r)) := by
  intro x y z d p n w u h
  exact ⟨0, fun a => rfl⟩

theorem multilinear_coeffAdd {f g : TermsAt L r}
    (hf : Multilinear f) (hg : Multilinear g) :
    Multilinear (coeffAdd f g) := by
  intro x y z d p n w u h
  obtain ⟨F, hF⟩ := hf w u h
  obtain ⟨G, hG⟩ := hg w u h
  refine ⟨F + G, fun a => ?_⟩
  change Slot f w u h a + Slot g w u h a = (F + G) a
  rw [hF, hG, LinearMap.add_apply]

theorem multilinear_coeffScale (c : k) {f : TermsAt L r}
    (hf : Multilinear f) : Multilinear (coeffScale c f) := by
  intro x y z d p n w u h
  obtain ⟨F, hF⟩ := hf w u h
  refine ⟨c • F, fun a => ?_⟩
  change c • Slot f w u h a = (c • F) a
  rw [hF, LinearMap.smul_apply]

/-- The original word-level read of the Hochschild coboundary. -/
abbrev boundaryRead (f : TermsAt L r) (w : Walk L x y)
    (e : w.deg + r = n) : (Table.hom L x y).X (n+1) :=
  (Table.hom L x y).d n (f w e) - rhs f w (congrArg (· + 1) e)

private theorem boundary_coeffZero (w : Walk L x y) (e : w.deg + r = n) :
    boundaryRead (coeffZero (L:=L) (r:=r)) w e = 0 := by
  change (Table.hom L x y).d n 0 -
    rhs (coeffZero (L:=L) (r:=r)) w (congrArg (· + 1) e) = 0
  rw [map_zero, rhs_coeffZero, sub_zero]

private theorem boundary_coeffAdd (f g : TermsAt L r)
    (w : Walk L x y) (e : w.deg + r = n) :
    boundaryRead (coeffAdd f g) w e = boundaryRead f w e + boundaryRead g w e := by
  change (Table.hom L x y).d n (f w e + g w e) -
    rhs (coeffAdd f g) w (congrArg (· + 1) e) =
    ((Table.hom L x y).d n (f w e) - rhs f w (congrArg (· + 1) e)) +
    ((Table.hom L x y).d n (g w e) - rhs g w (congrArg (· + 1) e))
  rw [map_add, rhs_coeffAdd]
  abel

private theorem boundary_coeffScale (a : k) (f : TermsAt L r)
    (w : Walk L x y) (e : w.deg + r = n) :
    boundaryRead (coeffScale a f) w e = a • boundaryRead f w e := by
  change (Table.hom L x y).d n (a • f w e) -
    rhs (coeffScale a f) w (congrArg (· + 1) e) =
    a • ((Table.hom L x y).d n (f w e) - rhs f w (congrArg (· + 1) e))
  rw [map_smul, rhs_coeffScale, smul_sub]

theorem CohomologousAt.refl (c : Cycle L (p+1)) : CohomologousAt (p:=p) c c := by
  refine ⟨coeffZero, multilinear_coeffZero, ?_⟩
  intro x y n w wd
  have readDeg : w.deg + (p+1) = n+1 := by omega
  change c.terms w readDeg - c.terms w readDeg =
    boundaryRead (coeffZero (L:=L) (r:=p-1+1)) w wd
  rw [sub_self, boundary_coeffZero]

theorem CohomologousAt.symm {c e : Cycle L (p+1)}
    (h : CohomologousAt (p:=p) c e) : CohomologousAt (p:=p) e c := by
  obtain ⟨b, hb, read⟩ := h
  refine ⟨coeffScale (-1 : k) b, multilinear_coeffScale (-1 : k) hb, ?_⟩
  intro x y n w wd
  have readDeg : w.deg + (p+1) = n+1 := by omega
  have old : c.terms w readDeg - e.terms w readDeg = boundaryRead b w wd := read w wd
  change e.terms w readDeg - c.terms w readDeg = boundaryRead (coeffScale (-1 : k) b) w wd
  rw [boundary_coeffScale, neg_one_smul, ← old]
  exact (neg_sub _ _).symm

theorem CohomologousAt.trans {c e f : Cycle L (p+1)}
    (h₁ : CohomologousAt (p:=p) c e) (h₂ : CohomologousAt (p:=p) e f) :
    CohomologousAt (p:=p) c f := by
  obtain ⟨b₁, hb₁, read₁⟩ := h₁
  obtain ⟨b₂, hb₂, read₂⟩ := h₂
  refine ⟨coeffAdd b₁ b₂, multilinear_coeffAdd hb₁ hb₂, ?_⟩
  intro x y n w wd
  have readDeg : w.deg + (p+1) = n+1 := by omega
  have old₁ : c.terms w readDeg - e.terms w readDeg = boundaryRead b₁ w wd := read₁ w wd
  have old₂ : e.terms w readDeg - f.terms w readDeg = boundaryRead b₂ w wd := read₂ w wd
  change c.terms w readDeg - f.terms w readDeg = boundaryRead (coeffAdd b₁ b₂) w wd
  rw [boundary_coeffAdd, ← old₁, ← old₂]
  abel

theorem cohomologousAt_equivalence (p : ℤ) :
    Equivalence (fun c e : Cycle L (p+1) => CohomologousAt (p:=p) c e) :=
  ⟨CohomologousAt.refl, CohomologousAt.symm, CohomologousAt.trans⟩

#print axioms multilinear_coeffZero
#print axioms multilinear_coeffAdd
#print axioms multilinear_coeffScale
#print axioms cohomologousAt_equivalence
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
