import HigherReconstruction.HRMarkedCFOriginalS2ArcEnumPermutation31
import HigherReconstruction.HRMarkedCFActualArcFixedColourSwap31
import HigherReconstruction.HHAngularCFAlternating

/-! The fixed coefficient on the same actual refilled parent
changes by exactly the sign of its original arc enumeration.
Apply the original finite alternating theorem to the now verified
literal parent tau, not an abstract substitute for the coefficient. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open scoped Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1550000

theorem cfOriginalS2FixedColourEnum_sign31 (P : Palette k I) (s : Axis b I → ℕ)
    (d : Vertex b m → ℤ) (x : Inputs (Vertex b m) k I) (hs : Small s)
    (ord ord' : Fin G.arcs.card ≃ ↥G.arcs)
    (u : CFOriginalS2RefillSelection31 F L h) (c : ↥G.arcs → Option I) :
    cfActualArcFixedColourWeight31 P s d x (cfOriginalS2RefilledColouredOrder31 F L h ord' u c) =
      ((Equiv.Perm.sign (cfActualEnumPermutation31 ord ord') : ℤ):k) •
        cfActualArcFixedColourWeight31 P s d x (cfOriginalS2RefilledColouredOrder31 F L h ord u c) := by
  let f := cfOriginalS2ArcValueRead31 F L h u c
  let z : List ↥G.arcs → Exterior k I := fun l => cfActualArcFixedColourWeight31 P s d x (l.map f)
  have ha : Alternates z := by
    intro l r a t _
    simp only [z,List.map_append,List.map_cons]
    exact cfActualArcFixedColourWeight_swap31 P s d x hs (l.map f) (r.map f) (f a) (f t)
  let l : List ↥G.arcs := List.ofFn ord
  have hall (a : ↥G.arcs) : a ∈ l := List.mem_ofFn.mpr (ord.surjective a)
  have hn : l.Nodup := List.nodup_ofFn.mpr ord.injective
  have e := alternating_sign z (k:=k) ha l hall hn (cfActualEnumPermutation31 ord ord')
  change z ((List.ofFn ord).map (cfActualEnumPermutation31 ord ord')) =
    ((Equiv.Perm.sign (cfActualEnumPermutation31 ord ord') : ℤ):k) • z (List.ofFn ord) at e
  rw [cfActualEnumPermutation_list31] at e
  simpa only [z,f,cfOriginalS2RefilledOrd_map31] using e

theorem cfOriginalS2FixedColourGrouped_sign31 (P : Palette k I) (s : Axis b I → ℕ)
    (d : Vertex b m → ℤ) (x : Inputs (Vertex b m) k I) (hs : Small s)
    (ord : Fin G.arcs.card ≃ ↥G.arcs)
    (u : CFOriginalS2RefillSelection31 F L h) (c : ↥G.arcs → Option I) :
    let g := cfOriginalS2GroupedOrd31 F L h
    let cc := (cfOriginalS2ColourSplit31 F L h I) c
    cfActualArcFixedColourWeight31 P s d x (cfOriginalS2RefilledColouredOrder31 F L h ord u c) =
      ((Equiv.Perm.sign (cfActualEnumPermutation31 g ord) : ℤ):k) •
        cfActualArcFixedColourWeight31 P s d x
          (cfOriginalS2InnerParentColouredWord31 F L h cc.1 ++
           cfOriginalS2OuterParentColouredWord31 F L h u cc.2) := by
  dsimp only
  rw [cfOriginalS2FixedColourEnum_sign31 F L h P s d x hs (cfOriginalS2GroupedOrd31 F L h) ord u c,
    cfOriginalS2GroupedWord_actual31]

#print axioms cfOriginalS2FixedColourEnum_sign31
#print axioms cfOriginalS2FixedColourGrouped_sign31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
