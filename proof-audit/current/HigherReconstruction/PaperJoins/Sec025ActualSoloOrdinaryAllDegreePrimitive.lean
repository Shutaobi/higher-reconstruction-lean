import HigherReconstruction.DiagonalSignedExact
import HigherReconstruction.PaperJoins.Sec025NativeMulticolourWalkCurryToOrdinary

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open DiagonalWeights DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open Table.Walk Table.Walk.AmbientOrdinary25
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ} {D : RawDG k g}
  {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
local notation "B" => (Table.single U)
set_option maxHeartbeats 850000
set_option maxRecDepth 5200

private theorem soloTwistMono25 {V : Type v} [AddCommGroup V] (l : ℤ) :
    Function.Injective (fun z : V => twist l z) := by
  intro a b h
  by_cases t : l%2=0 <;> simpa [twist,t] using h

private theorem soloTwistSub25 {V : Type v} [AddCommGroup V] (l : ℤ) (a b : V) :
    twist l (a-b) = twist l a - twist l b := by
  unfold twist
  split <;> abel

/-- Eliminate the equality of the two grading indices before constructing
a dependent slot or applying either Taylor map. -/
private theorem soloPrimitive_atEqualIndices25 (r p : ℤ) (same : r = p)
    (C E : Product B (p+1)) (hC : OrdinaryClosed C) (hE : OrdinaryClosed E) :
    (∃ f : Walk.TermsAt B r, Walk.Multilinear (L:=B) (r:=r) f ∧
      ∀ {x y : Unit} {n : ℤ} (w : Walk B x y) (h : w.deg+r=n),
        (ordinaryToWalkCycle C hC).terms w (n:=n+1) (by omega) -
          (ordinaryToWalkCycle E hE).terms w (n:=n+1) (by omega) =
        ((B).hom x y).d n (f w h) - Walk.rhs f w (congrArg (·+1) h)) ↔
    ∃ V : Product B p, ∀ {x y : Unit} {n : ℤ} (w : Walk B x y) (h : w.deg+p=n),
      terms C w (n:=n+1) (by omega) - terms E w (n:=n+1) (by omega) =
        ordinaryDifferential (terms V) w h := by
  subst r
  constructor
  · rintro ⟨f,hf,he⟩
    have hf' : Walk.Multilinear (L:=B) (r:=p) f := by
      intro x y z d j n l u h
      exact @hf x y z d j n l u h
    refine ⟨signedProductOfTerms25 (L:=B) (r:=p) f hf',?_⟩
    intro x y n w h
    apply soloTwistMono25 (signExp (p+1) (degrees w))
    exact (soloTwistSub25 _ _ _).trans
      ((he w h).trans (signedProduct_differential25 (L:=B) (r:=p) f hf' w h).symm)
  · rintro ⟨v,hv⟩
    refine ⟨translate (L:=B) (r:=p) (terms v),?_,?_⟩
    · intro x y z d j n l u h
      exact translate_linear (L:=B) (r:=p) (f:=terms v) (terms_linear v)
        (x:=x) (y:=y) (z:=z) (d:=d) (p:=j) (n:=n) l u h
    · intro x y n w h
      change twist (signExp (p+1) (degrees w)) (terms C w _) -
        twist (signExp (p+1) (degrees w)) (terms E w _) = _
      rw [← soloTwistSub25,hv w h]
      exact ordinaryDifferential_to_actual_rhs (terms v) w h

/-- Equality of the actual raw classes, in arbitrary degree, is equivalent to
one honest ordinary primitive on the SAME entire product, including empty words. -/
theorem originalSoloOrdinary_quotient_iff_primitive25
    (p : ℤ) (C E : Product B (p+1)) (hC : OrdinaryClosed C) (hE : OrdinaryClosed E) :
    D.bar.cls p (toBar N (ordinaryToWalkCycle C hC)) =
      D.bar.cls p (toBar N (ordinaryToWalkCycle E hE)) ↔
    ∃ V : Product B p, ∀ {x y : Unit} {n : ℤ} (w : Walk B x y) (h : w.deg+p=n),
      terms C w (n:=n+1) (by omega) - terms E w (n:=n+1) (by omega) =
        ordinaryDifferential (terms V) w h := by
  rw [quotient_iff N]
  exact soloPrimitive_atEqualIndices25 (U:=U) (p-1+1) p (by omega) C E hC hE

#print axioms originalSoloOrdinary_quotient_iff_primitive25
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
