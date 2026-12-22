import HigherReconstruction.HRMarkedCFOriginalS2ColourSource31

/-! At fixed original source and fixed actual CF colour, the relevant
literal factor has exactly the original arrows. Consequently this split
keeps the multiplicities of exterior labels and the single Euler label. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
variable {I : Type} (c : ↥G.arcs → Option I) (r : Option I)
set_option maxHeartbeats 1500000

abbrev CFOriginalS2ParentColourFibre31 (q : Fin (b+1)) :=
  {a : ↥G.arcs // a.val.1 = q ∧ c a = r}

abbrev CFOriginalS2InnerColourFibre31 (q : Fin F.aerials.card) :=
  {i : CFOriginalS2InnerAxis31 F L h //
    ((cfActualInnerFactor31 F L h).factor.edge i).1 = q ∧
      ((cfOriginalS2ColourSplit31 F L h I) c).1 i = r}

abbrev CFOriginalS2OutsideColourFibre31 (q : Fin (b+1-F.aerials.card)) :=
  {i : CFOriginalS2OutsideAxis31 F L h //
    ((cfActualOutsideFactor31 F L h).factor.edge i).1 = q ∧
      ((cfOriginalS2ColourSplit31 F L h I) c).2 i = r}

def cfOriginalS2InnerColourFibre_equiv31 (q : Fin F.aerials.card) :
    CFOriginalS2InnerColourFibre31 F L h c r q ≃
      CFOriginalS2ParentColourFibre31 c r (L.ia q).val := by
  let e := cfRealActualAxes31 F L h
  refine Equiv.ofBijective (fun i => ⟨e (.inl i.val),
    ⟨(cfOriginalS2InnerSource_eq31 F L h i.val q).mpr i.property.1,i.property.2⟩⟩) ?_
  constructor
  · intro i j hEq
    apply Subtype.ext
    exact Sum.inl.inj (e.injective (congrArg Subtype.val hEq))
  · intro a
    have ha : a.val.val.1 ∈ F.aerials := by
      rw [a.property.1]
      exact (L.ia q).property
    obtain ⟨i,hi⟩ := cfOriginalS2Source_has_inner31 F L h a.val ha
    have hs : (e (.inl i)).val.1 = (L.ia q).val := by
      rw [show e (.inl i) = a.val from hi]
      exact a.property.1
    have hc : c (e (.inl i)) = r := by
      rw [show e (.inl i) = a.val from hi]
      exact a.property.2
    exact ⟨⟨i,⟨(cfOriginalS2InnerSource_eq31 F L h i q).mp hs,hc⟩⟩,Subtype.ext hi⟩

def cfOriginalS2OutsideColourFibre_equiv31 (q : Fin (b+1-F.aerials.card)) :
    CFOriginalS2OutsideColourFibre31 F L h c r q ≃
      CFOriginalS2ParentColourFibre31 c r (L.oa q).val := by
  let e := cfRealActualAxes31 F L h
  refine Equiv.ofBijective (fun i => ⟨e (.inr i.val),
    ⟨(cfOriginalS2OutsideSource_eq31 F L h i.val q).mpr i.property.1,i.property.2⟩⟩) ?_
  constructor
  · intro i j hEq
    apply Subtype.ext
    exact Sum.inr.inj (e.injective (congrArg Subtype.val hEq))
  · intro a
    have ha : a.val.val.1 ∉ F.aerials := by
      rw [a.property.1]
      exact (L.oa q).property
    obtain ⟨i,hi⟩ := cfOriginalS2Source_has_outer31 F L h a.val ha
    have hs : (e (.inr i)).val.1 = (L.oa q).val := by
      rw [show e (.inr i) = a.val from hi]
      exact a.property.1
    have hc : c (e (.inr i)) = r := by
      rw [show e (.inr i) = a.val from hi]
      exact a.property.2
    exact ⟨⟨i,⟨(cfOriginalS2OutsideSource_eq31 F L h i q).mp hs,hc⟩⟩,Subtype.ext hi⟩

#print axioms cfOriginalS2InnerColourFibre_equiv31
#print axioms cfOriginalS2OutsideColourFibre_equiv31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
