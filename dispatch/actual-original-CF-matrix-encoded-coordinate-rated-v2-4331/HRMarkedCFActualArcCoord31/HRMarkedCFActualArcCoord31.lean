import HigherReconstruction.HHAngularCFMatrixStep

/-! The true coordinate action at the target of a literal arc, on the
same encoded rigid tensor as original Eq.(9). This extends the original
slot read to the actual codimension-one parent without a dummy slot. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison PolyComparison.Flow Grid.CFSource
open scoped BigOperators Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    {b m : ℕ}
set_option maxHeartbeats 1550000

def cfActualArcCoord31 (P : Palette k I) (a : Arc b m) (r : Option I)
    (x : Inputs (Vertex b m) k I) : Inputs (Vertex b m) k I :=
  fun v => if a.2 = v then ((flag r).hit k).act P (x v) else x v

def cfActualArcBody31 (a : Arc b m) (r : Option I) (d : Vertex b m → ℤ) :
    Vertex b m → ℤ :=
  fun v => d v - if a.2 = v then axisDegree r else 0

theorem cfActualArcCoord_onSlot31 (P : Palette k I) (G : Graph b m) (e : Slot b m)
    (r : Option I) (x : Inputs (Vertex b m) k I) :
    cfActualArcCoord31 P (G.src e,G.dst e) r x = applyCoord P G (constant r) x e := rfl

omit [Fintype I] [DecidableEq I] in
theorem cfActualArcBody_onSlot31 (G : Graph b m) (e : Slot b m) (r : Option I)
    (d : Vertex b m → ℤ) :
    cfActualArcBody31 (G.src e,G.dst e) r d = subtract G (constant r) d e := rfl

theorem cfActualArcCoord_tensor31 (o : Weight.Labels I) (P : Palette k I)
    (a : Arc b m) (r : Option I) (s : Axis b I → ℕ) (x : Inputs (Vertex b m) k I)
    (h : Realizes o P) :
    operate (fun u => if u = a.2 then Grid.CFSource.coord o r else LinearMap.id)
      (encoded o s x) = encoded o s (cfActualArcCoord31 P a r x) := by
  rw [encoded,encoded,operate_word]
  congr 1
  funext v
  by_cases hv : v=a.2
  · subst v
    rw [if_pos rfl,payload,payload,cfActualArcCoord31,if_pos rfl,h]
  · rw [if_neg hv,LinearMap.id_apply,payload,payload,cfActualArcCoord31,if_neg (Ne.symm hv)]

theorem cfActualArcTargetLift31 (o : Weight.Labels I) (P : Palette k I)
    (a : Arc b m) (r : Option I) (s : Axis b I → ℕ) (x : Inputs (Vertex b m) k I)
    (d : Vertex b m → ℤ) (h : Realizes o P) :
    liftAt (total s d) a.2 (axisDegree r) (Grid.CFSource.coord o r) (encoded o s x) =
      Weight.χ k (-axisDegree r*prefixDegree s d a.2) •
        encoded o s (cfActualArcCoord31 P a r x) := by
  rw [liftAt,LinearMap.smul_apply,cfActualArcCoord_tensor31 o P a r s x h]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem cfActualArcBody_total31 (a : Arc b m) (r : Option I)
    (s : Axis b I → ℕ) (d : Vertex b m → ℤ) :
    bump (total s d) a.2 (axisDegree r) =
      total s (cfActualArcBody31 a r d) := by
  funext v
  simp only [bump,total,cfActualArcBody31]
  ring

#print axioms cfActualArcCoord_onSlot31
#print axioms cfActualArcBody_onSlot31
#print axioms cfActualArcCoord_tensor31
#print axioms cfActualArcTargetLift31
#print axioms cfActualArcBody_total31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
