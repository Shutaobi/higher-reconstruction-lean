import HigherReconstruction.HRMarkedCFOriginalS2GroupedWordRead31

/-! Given two enumerations of the actual original arcs, the unique
label permutation sends one entire ordered list to the other. Its
refilled list retains the same literal colour and target under the
original reattachment map. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross.Matrix
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)

def cfActualEnumPermutation31 {A : Type} {n : ℕ} (ord ord' : Fin n ≃ A) : Equiv.Perm A :=
  ord.symm.trans ord'

theorem cfActualEnumPermutation_list31 {A : Type} {n : ℕ} (ord ord' : Fin n ≃ A) :
    (List.ofFn ord).map (cfActualEnumPermutation31 ord ord') = List.ofFn ord' := by
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact congrArg ord' (ord.symm_apply_apply i)

def cfOriginalS2ArcValueRead31 {I : Type}
    (u : CFOriginalS2RefillSelection31 F L h) (c : ↥G.arcs → Option I)
    (a : ↥G.arcs) : CFActualColouredArc31 b m I :=
  (((cfOriginalS2RefilledArcs31 F L h u) a).val,c a)

theorem cfOriginalS2RefilledOrd_map31 {I : Type}
    (ord : Fin G.arcs.card ≃ ↥G.arcs)
    (u : CFOriginalS2RefillSelection31 F L h) (c : ↥G.arcs → Option I) :
    (List.ofFn ord).map (cfOriginalS2ArcValueRead31 F L h u c) =
      cfOriginalS2RefilledColouredOrder31 F L h ord u c := by
  rw [List.map_ofFn]
  rfl

#print axioms cfActualEnumPermutation_list31
#print axioms cfOriginalS2RefilledOrd_map31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
