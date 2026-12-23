import HigherReconstruction.PaperJoins.Sec043OriginalFixedPostnikovAndDg
import HigherReconstruction.PaperJoins.Sec043OriginalZeroPostnikovAndDg
import HigherReconstruction.PaperJoins.Sec043OriginalPairExtRank

/-! Both encodings of the *given* cutoff map in Theorem 4.3. An empty
homogeneous basis of zero cohomology has no distinguished unit letter.
The Ext matrix, the original dg algebras, and the marking are common to the
two presentations. No Nontrivial instance on either original total algebra
is an unconditional parameter of the main theorem. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone HigherReconstruction.HHPrimitive.Rebase
open HigherReconstruction.HHBarMap.DGSide
universe u
variable {k : Type u} [Field k]

private theorem origTotal43 (X : Negative k) (h : Nontrivial (X.Trunc 0)) :
    Nontrivial X.D.T := by
  letI := h
  exact originalTotalNontrivial X

private theorem targetTotal43 (X Y : Negative k) (θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0)
    (h : Nontrivial (X.Trunc 0)) : Nontrivial Y.D.T := by
  obtain ⟨⟨a,b,e⟩⟩ := h
  apply origTotal43 Y
  exact ⟨⟨θ a, θ b, fun hab => e (θ.injective hab)⟩⟩

/-- The two cases are exhaustive on the actual H⁰, not the cochain carrier. -/
theorem originalCutCases43 (X : Negative k) :
    Subsingleton (H X.D 0) ∨ Nontrivial (X.Trunc 0) := by
  rcases subsingleton_or_nontrivial (X.Trunc 0) with h | h
  · exact Or.inl ⟨fun x y => (baseLabel_bijective X).injective (h.elim _ _)⟩
  · exact Or.inr h

structure FixedLiveInput43 (X Y : Negative k) (θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0)
    (d : ℤ) (hd : 2 ≤ d) [Nontrivial X.D.T] [Nontrivial Y.D.T] where
  I : Type u
  J : Type u
  E : Model k I (X.Trunc 0)
  F : Model k J (Y.Trunc 0)
  t : Transition E (originalWordModel X)
  s : Transition F (originalWordModel Y)
  m : ∀ a, E.m [a] = 0
  n : ∀ a, F.m [a] = 0
  qi : Function.Bijective (Unary.onH (E.d₁_unary (originalWordModel X) t.amap))
  qi' : Function.Bijective (Unary.onH (F.d₁_unary (originalWordModel Y) s.amap))
  f : Arrow (Cut.model E m (show 1-d ≤ -1 by omega)) (Cut.model F n (show 1-d ≤ -1 by omega))
  f0 : f.f [] = 0
  inv : Function.Bijective (unary f.f)
  /-- θ is the induced map of the prescribed f, not a second free labeling. -/
  label : stagePhi m n (show 1-d ≤ -1 by omega) f
    (originalCoordinates X t m qi) (originalCoordinates Y s n qi') inv = θ

structure FixedAcyclicInput43 (X Y : Negative k) (d : ℤ) where
  I : ℤ → Type u
  J : ℤ → Type u
  bX : ∀ i, Module.Basis (I i) k (H X.D i)
  bY : ∀ i, Module.Basis (J i) k (H Y.D i)
  m : Arrays k (Sigma I) (Sigma I)
  n : Arrays k (Sigma J) (Sigma J)
  f : Arrays k (Cut.Index (cohomBarGrade I) (1-d)) (Cut.Index (cohomBarGrade J) (1-d))

inductive OriginalFixedCut43 (X Y : Negative k) (θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0)
    (d : ℤ) (hd : 2 ≤ d) : Type (u+1) where
  | acyclic (h : Subsingleton (H X.D 0)) (P : FixedAcyclicInput43 X Y d)
  | live (h : Nontrivial (X.Trunc 0))
      (P : @FixedLiveInput43 k _ X Y θ d hd (origTotal43 X h) (targetTotal43 X Y θ h))

structure FixedReadings43 where
  finiteAndAbove : Prop
  extending : Prop
  head : Prop
  cosForDG : Prop

def fixedReadings43 {X Y : Negative k} {θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0}
    {d : ℤ} {hd : 2 ≤ d} (c : OriginalFixedCut43 X Y θ d hd) : FixedReadings43 :=
  match c with
  | .acyclic h P =>
    ⟨True, zeroPrescribedExtension43 P.m P.n d P.f, zeroOriginalHeadComparison43 X Y θ h (1-d), True⟩
  | .live h P =>
    letI : Nontrivial X.D.T := origTotal43 X h
    letI : Nontrivial Y.D.T := targetTotal43 X Y θ h
    ⟨literalLeftFinite43 X ∧ literalLeftFinite43 Y ∧
      Intrinsic.Above (originalDGSide X) d ∧ Intrinsic.Above (originalDGSide Y) d,
      Extension θ P.m P.n (show 1-d ≤ -1 by omega) P.f,
      heads θ (quotientPresents X (HomBasis.choose X.D)) (quotientPresents Y (HomBasis.choose Y.D)) (1-d),
      HasEnvelope P.E P.m⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
theorem paperFixedPostnikovAllOriginalBranches43 (X Y : Negative k)
    (θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0) (d : ℤ) (hd : 2 ≤ d)
    (c : OriginalFixedCut43 X Y θ d hd)
    (hyp : (fixedReadings43 c).finiteAndAbove)
    (roots : Block.RootCondition k)
    (Z : Type u) [CommRing Z] [Algebra k Z] [Algebra Z (X.Trunc 0)]
    [IsScalarTower k Z (X.Trunc 0)] [IsNoetherianRing Z] [Module.Finite Z (X.Trunc 0)]
    [IsLocalRing Z] [IsAdicComplete (IsLocalRing.maximalIdeal Z) Z]
    (res : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z))) :
    let r := fixedReadings43 c
    let mx := originalPairExtMatrix43 X Y θ d
    let dg := ∃ z : Zigzag X.D Y.D, ∀ x, baseLabel Y (z.equiv 0 x) = θ (baseLabel X x)
    (r.extending ↔ mx) ∧ (mx ↔ r.head) ∧ (r.head ↔ r.extending) ∧
    (r.cosForDG → (mx ↔ dg)) := by
  cases c with
  | acyclic h P =>
    have e := paperZeroFixedPostnikovAndDg43 X Y θ h P.bX P.bY P.m P.n d P.f
      (fun i => originalPairExtRank43 X i d) (fun i => originalPairExtRank43 Y (Rebase.pair θ i) d)
    have raw (i : Pair k (X.Trunc 0)) : originalPairExtRank43 X i d =
        originalPairExtRank43 Y (Rebase.pair θ i) d :=
      ((originalPairEmpty43 X h).false i).elim
    have ex := e.1.mpr raw
    have hdLayer := e.2.1.mp raw
    have mx := originalPairExtMatrix_empty43 X Y θ h d
    exact ⟨⟨fun _ => mx,fun _ => ex⟩, ⟨fun _ => hdLayer,fun _ => mx⟩,
      ⟨fun _ => ex,fun _ => hdLayer⟩, fun _ => ⟨fun _ => e.2.2.2,fun _ => mx⟩⟩
  | live h P =>
    letI : Nontrivial X.D.T := origTotal43 X h
    letI : Nontrivial Y.D.T := targetTotal43 X Y θ h
    obtain ⟨fx,fy,v,w⟩ := hyp
    have e := paperFixedPostnikovAndDg43 X Y P.t P.s P.m P.n P.qi P.qi' d hd
      fx fy v w roots Z res P.f P.f0 P.inv
    dsimp only at e
    rw [P.label] at e
    have ranks := originalPairExtMatrix_iff_Matches43 X Y θ d (IsLocalRing.maximalIdeal Z)
      (IsLocalRing.maximalIdeal_le_jacobson ⊥) res
    exact ⟨e.1.trans ranks.symm, ranks.trans e.2.1, e.2.2.1,
      fun env => ranks.trans (e.2.2.2.2 env)⟩

#print axioms originalCutCases43
#print axioms paperFixedPostnikovAllOriginalBranches43
end HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
end