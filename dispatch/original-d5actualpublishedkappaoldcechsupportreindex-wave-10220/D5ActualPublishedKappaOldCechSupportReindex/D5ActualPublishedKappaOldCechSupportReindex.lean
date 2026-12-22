import D5ActualOriginalFirstOrderedAtlas

/-! The exact reindex from the original Fin6 order (sixth first)
to the published closed-fibre order (sixth last) on the named
six charts. The source supports of mixed pairs and triples are
read literally, before introducing any signed comparison. -/

namespace HigherReconstruction.D5ActualAffine

def nativeD5PublishedKappaOrderPosition : Option (Fin 5) → Fin 6
  | none => Fin.last 5
  | some a => a.castSucc

theorem nativeD5PublishedKappaOldResidual_order (a b : Fin 5) :
    nativeD5PublishedKappaOrderPosition (nativeD5SixChartIndex a.succ) <
      nativeD5PublishedKappaOrderPosition (nativeD5SixChartIndex b.succ) ↔ a < b :=
  Iff.rfl

theorem nativeD5PublishedKappaOldCross_order (a : Fin 5) :
    nativeD5PublishedKappaOrderPosition (nativeD5SixChartIndex a.succ) <
      nativeD5PublishedKappaOrderPosition (nativeD5SixChartIndex 0) :=
  a.isLt

theorem nativeD5PublishedKappaOldCross_support (a : Fin 5) :
    ({0, a.succ} : Finset (Fin 6)).image nativeD5SixChartIndex = {none, some a} := by
  have h₀ : nativeD5SixChartIndex (0 : Fin 6) = none := rfl
  have ha : nativeD5SixChartIndex a.succ = some a := rfl
  rw [Finset.image_insert, Finset.image_singleton, h₀, ha]

theorem nativeD5PublishedKappaOldMixedTriple_support (a b : Fin 5) :
    ({0, a.succ, b.succ} : Finset (Fin 6)).image nativeD5SixChartIndex = {none, some a, some b} := by
  have h₀ : nativeD5SixChartIndex (0 : Fin 6) = none := rfl
  have ha : nativeD5SixChartIndex a.succ = some a := rfl
  have hb : nativeD5SixChartIndex b.succ = some b := rfl
  rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, h₀, ha, hb]

#print axioms nativeD5PublishedKappaOldResidual_order
#print axioms nativeD5PublishedKappaOldCross_order
#print axioms nativeD5PublishedKappaOldCross_support
#print axioms nativeD5PublishedKappaOldMixedTriple_support

end HigherReconstruction.D5ActualAffine
