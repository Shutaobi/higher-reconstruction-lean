import HigherReconstruction.HRMarkedCFOriginalS2ActualLeibnizIndex31

/-! Literal colouring of the surviving original graph is precisely its
colour data on the already pinned inside and outside factors. This uses
the same original row-to-arc equivalence used to read the face integral. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1200000

abbrev CFOriginalS2InnerAxis31 := (cfActualInnerFactor31 F L h).factor.Axis

def cfOriginalS2ColourSplit31 (I : Type) : (↥G.arcs → Option I) ≃
    ((CFOriginalS2InnerAxis31 F L h → Option I) ×
      (CFOriginalS2OutsideAxis31 F L h → Option I)) where
  toFun c := (fun i => c ((cfRealActualAxes31 F L h) (.inl i)),
    fun j => c ((cfRealActualAxes31 F L h) (.inr j)))
  invFun c := fun a => Sum.elim c.1 c.2 ((cfRealActualAxes31 F L h).symm a)
  left_inv c := by
    funext a
    let e := cfRealActualAxes31 F L h
    obtain ⟨u,rfl⟩ := e.surjective a
    change Sum.elim (fun i => c (e (.inl i))) (fun j => c (e (.inr j)))
        (e.symm (e u)) = c (e u)
    rw [e.symm_apply_apply]
    cases u <;> rfl
  right_inv c := by
    let e := cfRealActualAxes31 F L h
    apply Prod.ext
    · funext i
      change Sum.elim c.1 c.2 (e.symm (e (.inl i))) = c.1 i
      rw [e.symm_apply_apply]
      rfl
    · funext j
      change Sum.elim c.1 c.2 (e.symm (e (.inr j))) = c.2 j
      rw [e.symm_apply_apply]
      rfl

theorem cfOriginalS2ColourSplit_inner31 {I : Type} (c : ↥G.arcs → Option I)
    (i : CFOriginalS2InnerAxis31 F L h) :
    ((cfOriginalS2ColourSplit31 F L h I) c).1 i =
      c ((cfRealActualAxes31 F L h) (.inl i)) := rfl

theorem cfOriginalS2ColourSplit_outer31 {I : Type} (c : ↥G.arcs → Option I)
    (i : CFOriginalS2OutsideAxis31 F L h) :
    ((cfOriginalS2ColourSplit31 F L h I) c).2 i =
      c ((cfRealActualAxes31 F L h) (.inr i)) := rfl

theorem cfOriginalS2InnerSource31 (i : CFOriginalS2InnerAxis31 F L h) :
    ((cfRealActualAxes31 F L h) (.inl i)).val.1 =
      (L.ia (((cfActualInnerFactor31 F L h).factor.edge i).1)).val :=
  congrArg (fun q : Arc b m => q.1) (cfRealFactorAxis_inner31 F L h i)

theorem cfOriginalS2OutsideSource31 (i : CFOriginalS2OutsideAxis31 F L h) :
    ((cfRealActualAxes31 F L h) (.inr i)).val.1 =
      (L.oa (((cfActualOutsideFactor31 F L h).factor.edge i).1)).val :=
  congrArg (fun q : Fin (b+1) × Option (Vertex b m) => q.1)
    (cfRealFactorAxis_outer31 F L h i)

#print axioms cfOriginalS2ColourSplit31
#print axioms cfOriginalS2ColourSplit_inner31
#print axioms cfOriginalS2ColourSplit_outer31
#print axioms cfOriginalS2InnerSource31
#print axioms cfOriginalS2OutsideSource31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
