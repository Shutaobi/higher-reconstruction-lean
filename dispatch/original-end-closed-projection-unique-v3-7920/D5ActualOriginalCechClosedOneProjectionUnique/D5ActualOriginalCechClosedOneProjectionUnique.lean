import D5ActualOriginalCechClosedOneReverse

/-! A closed original all-tuple 1-cochain is determined by its
increasing pair coordinates. This uses only its diagonal and reversal
identities on the genuinely intersected opens. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

theorem nativeD5OriginalCechPair_eta (t : Fin 2 → Fin 6) :
    nativeD5OriginalCechPairIndex (t 0) (t 1) = t := by
  funext k
  fin_cases k <;> rfl

def nativeD5OriginalCechStrictPair {i j : Fin 6} (h : i < j) : StacksIncreasingIndex 6 1 :=
  OrderEmbedding.ofStrictMono (nativeD5OriginalCechPairIndex i j) (by
    intro a b hab
    have hab' : a.val < b.val := hab
    have hb' : b.val < 2 := b.isLt
    have ha : a = 0 := Fin.ext (show a.val = 0 by omega)
    have hb : b = 1 := Fin.ext (show b.val = 1 by omega)
    subst a
    subst b
    exact h)

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
local notation "E" => nativeActualMeetEndModuleSheaf T

theorem nativeD5OriginalEndCechAllTupleProjection_closedOne_unique
    (c d : NativeD5OriginalEndCechAllTupleSlots K T 1)
    (hc : nativeD5OriginalEndCechAllTupleDifferential K T 1 c = 0)
    (hd : nativeD5OriginalEndCechAllTupleDifferential K T 1 d = 0)
    (same : nativeD5OriginalEndCechAllTupleProjection K T 1 c =
      nativeD5OriginalEndCechAllTupleProjection K T 1 d) : c = d := by
  have strict (i j : Fin 6) (h : i < j) :
      c (nativeD5OriginalCechPairIndex i j) = d (nativeD5OriginalCechPairIndex i j) :=
    congrFun same (nativeD5OriginalCechStrictPair h)
  have pair (i j : Fin 6) :
      c (nativeD5OriginalCechPairIndex i j) = d (nativeD5OriginalCechPairIndex i j) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact strict i j hij
    · exact (nativeD5OriginalEndCechAllTupleClosedOne_diagonal K T c hc i).trans
        (nativeD5OriginalEndCechAllTupleClosedOne_diagonal K T d hd i).symm
    · let q := nativeActualSectionsOfOpenEq E (nativeD5OriginalCechPairOpen_swap K j i)
      apply q.injective
      exact (nativeD5OriginalEndCechAllTupleClosedOne_reverse K T c hc j i).trans
        ((congrArg (fun z : chartSections
            (nativeD5OriginalCechTupleOpen K (nativeD5OriginalCechPairIndex j i)) E => -z)
            (strict j i hji)).trans
          (nativeD5OriginalEndCechAllTupleClosedOne_reverse K T d hd j i).symm)
  funext t
  have ht := nativeD5OriginalCechPair_eta t
  obtain ⟨i,j,ht⟩ : ∃ i j, t = nativeD5OriginalCechPairIndex i j := ⟨t 0,t 1,ht.symm⟩
  subst t
  exact pair i j

#print axioms nativeD5OriginalCechPair_eta
#print axioms nativeD5OriginalEndCechAllTupleProjection_closedOne_unique
end HigherReconstruction.D5ActualAffine
end
