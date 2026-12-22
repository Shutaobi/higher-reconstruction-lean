import HigherReconstruction.DiagonalWalkTableHomLiftSlots31
import HigherReconstruction.DiagonalWalkRawTerms31

/-! The pointed-slot evaluation of the existing up belongs to
the actual full multilinear cochain space. This is not yet a statement
about differentials or Hochschild classes. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open TableHomLift31
universe u v w
variable {k : Type u} [Field k] {S : Type w} (L : Table.{u,v,w} k S)
variable {r : ℤ}

theorem homLiftTermsUp_multilinear31 (f : TermsAt L r) (hf : Multilinear f) :
    Multilinear (homLiftTermsUp31 L f) := by
  intro x y z d p n v w h
  have h₀ : (homLiftWalkDown31 L v).deg + (p - 1 + (homLiftWalkDown31 L w).deg) + r = n := by
    simpa only [homLiftWalkDown_deg31] using h
  obtain ⟨e,he⟩ := hf (p:=p) (n:=n) (homLiftWalkDown31 L v) (homLiftWalkDown31 L w) h₀
  let D := (componentEquiv (L.hom d y) p).symm
  let U := componentEquiv (L.hom x z) n
  refine ⟨U.toLinearMap.comp (e.comp D.toLinearMap), ?_⟩
  intro a
  exact (homLiftTermsUp_slot31 L f v w h a).trans
    (congrArg (fun b : (L.hom x z).X n => U b) (he (D a)))

def homLiftActualWalkCochain31 (f : multilinearTerms31 L r) :
    multilinearTerms31 (liftTable L) r :=
  ⟨rawOfTerms31 (homLiftTermsUp31 L (rawCoeff31 f.val)), by
    change Multilinear (rawCoeff31 (rawOfTerms31 (homLiftTermsUp31 L (rawCoeff31 f.val))))
    rw [rawCoeff_rawOfTerms31]
    exact homLiftTermsUp_multilinear31 L (rawCoeff31 f.val) f.property⟩

theorem homLiftActualWalkCochain_coeff31 (f : multilinearTerms31 L r) :
    @Eq (TermsAt (liftTable L) r) (rawCoeff31 (homLiftActualWalkCochain31 L f).val)
      (homLiftTermsUp31 L (rawCoeff31 f.val)) :=
  rawCoeff_rawOfTerms31 (homLiftTermsUp31 L (rawCoeff31 f.val))

#print axioms homLiftTermsUp_multilinear31
#print axioms homLiftActualWalkCochain_coeff31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
