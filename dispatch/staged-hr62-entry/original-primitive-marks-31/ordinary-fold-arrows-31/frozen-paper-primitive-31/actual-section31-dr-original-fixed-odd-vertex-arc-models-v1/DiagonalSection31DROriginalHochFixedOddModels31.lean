import HigherReconstruction.DiagonalSection31DROriginalHochSidePointModel31
import HigherReconstruction.DiagonalSection31DROriginalHochSideIntervalRows31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOneEndpointIff31

/-! The fixed and odd vertex/arc models for the same installed strict
maps. The old array edges are read through frozen Hochschild.identify,
not replaced by other edges. The two actual maps have the original
strict vertex action. There is no claim of an inverse. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex

open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.CompletedInterval (ev)
open DR.Simplicial
open scoped TensorProduct

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]

private theorem originalHochSide_endpoint_iff31 (P : Palette k I) (j : Side) (W : ℕ)
    (z : OriginalHochSideWires31 P j W) (u : DR.Vert P j (W:ℤ)) (e : Fin 2) :
    let A := originalHochSideOps31 P j W
    A.restrict (fun _ : Fin 1 => e) (A.omegaWireCoords31 z) = (originalHochSidePointEquiv31 P j W u).val ↔
      ∀ m, ev (if e = 0 then (1:k) else 0) (z.1.val m) =
        IntervalQuotient.cut P j (W:ℤ) 1 m (DR.Hochschild.initial u) := by
  intro A
  let y : A.Zero 0 := (originalHochSidePointEquiv31 P j W u).val
  let p := A.pointEquiv y
  have h : y = A.pointEquiv.symm p := (A.pointEquiv.symm_apply_apply y).symm
  change A.restrict (fun _ : Fin 1 => e) (A.omegaWireCoords31 z) = y ↔ _
  rw [h, A.omegaWireCoords_endpoint_iff31 z e p]
  constructor
  · intro eq m
    exact (eq m).trans (originalHochSidePoint_scalar31 P j W u m)
  · intro eq m
    exact (eq m).trans (originalHochSidePoint_scalar31 P j W u m).symm

private theorem originalHochSide_level_iff31 (P : Palette k I) (j : Side) (W : ℕ)
    (u v : DR.Vert P j (W:ℤ)) (z : OriginalHochSideWires31 P j W) (m : ℕ) :
    DR.Hochschild.level u v m (z.1.val m) (z.2.val m) ↔
      (ev (0:k) (z.1.val m) = IntervalQuotient.cut P j (W:ℤ) 1 m (DR.Hochschild.initial u) ∧
        ev (1:k) (z.1.val m) = IntervalQuotient.cut P j (W:ℤ) 1 m (DR.Hochschild.initial v)) ∧
      (originalHochSideCurvatureRow31 P j W z m ∧ originalHochSideEvolutionRow31 P j W z m) :=
  ⟨fun h => ⟨⟨h.start,h.finish⟩,⟨h.curvature,h.evolution⟩⟩,
    fun h => ⟨h.1.1,h.1.2,h.2.1,h.2.2⟩⟩

private theorem originalHochSide_levels_iff31 (P : Palette k I) (j : Side) (W : ℕ)
    (u v : DR.Vert P j (W:ℤ)) (z : OriginalHochSideWires31 P j W) :
    let A := originalHochSideOps31 P j W
    let X : A.Zero 1 := A.omegaWireCoords31 z
    (∀ m, DR.Hochschild.level u v m (z.1.val m) (z.2.val m)) ↔
      A.MC X ∧
        (A.restrict (fun _ : Fin 1 => (1:Fin 2)) X = (originalHochSidePointEquiv31 P j W u).val ∧
          A.restrict (fun _ : Fin 1 => (0:Fin 2)) X = (originalHochSidePointEquiv31 P j W v).val) := by
  intro A X
  have hs := originalHochSide_endpoint_iff31 P j W z u (1:Fin 2)
  have ht := originalHochSide_endpoint_iff31 P j W z v (0:Fin 2)
  have hc := originalHochSide_mc_iff_rows31 P j W z
  have h₀ : (1:Fin 2) ≠ 0 := by decide
  have h₁ : (0:Fin 2) = 0 := rfl
  let read (m : ℕ) := originalHochSide_level_iff31 P j W u v z m
  constructor
  · intro h
    refine ⟨hc.mpr (fun m => ((read m).mp (h m)).2), ?_, ?_⟩
    · exact hs.mpr (fun m => by simpa only [if_neg h₀] using ((read m).mp (h m)).1.1)
    · exact ht.mpr (fun m => by simpa only [if_pos h₁] using ((read m).mp (h m)).1.2)
  · intro h m
    refine (read m).mpr ⟨⟨?_,?_⟩,hc.mp h.1 m⟩
    · simpa only [if_neg h₀] using (hs.mp h.2.1 m)
    · simpa only [if_pos h₁] using (ht.mp h.2.2 m)

private def originalHochSidePackArc31 (P : Palette k I) (j : Side) (W : ℕ)
    (u v : DR.Vert P j (W:ℤ)) :
    {X : (originalHochSideOps31 P j W).Zero 1 //
      (originalHochSideOps31 P j W).MC X ∧
        ((originalHochSideOps31 P j W).restrict (fun _ : Fin 1 => (1 : Fin 2)) X =
          (originalHochSidePointEquiv31 P j W u).val ∧
         (originalHochSideOps31 P j W).restrict (fun _ : Fin 1 => (0 : Fin 2)) X =
          (originalHochSidePointEquiv31 P j W v).val)} ≃
      (originalHochSideMC31 P j W).Arc
        (originalHochSidePointEquiv31 P j W u) (originalHochSidePointEquiv31 P j W v) where
  toFun x := ⟨⟨x.val,x.property.1⟩, Subtype.ext x.property.2.1, Subtype.ext x.property.2.2⟩
  invFun y := ⟨y.val.val,y.val.property, congrArg Subtype.val y.property.1, congrArg Subtype.val y.property.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

private def originalHochSideArc31 (P : Palette k I) (j : Side) (W : ℕ)
    (u v : DR.Vert P j (W:ℤ)) :
    DR.Hochschild.Omega u v ≃ (originalHochSideMC31 P j W).Arc
      (originalHochSidePointEquiv31 P j W u) (originalHochSidePointEquiv31 P j W v) := by
  let A := originalHochSideOps31 P j W
  let e : OriginalHochSideWires31 P j W ≃ A.Zero 1 := A.omegaWireCoords31
  exact (e.subtypeEquiv (fun z => originalHochSide_levels_iff31 P j W u v z)).trans
    (originalHochSidePackArc31 P j W u v)

def originalFixedHochMCModel31 (P : Palette k I) (W : ℕ) :
    DR.Simplicial.Model (DR.arrays P .fixed (W:ℤ)) (originalHochSideMC31 P .fixed W) :=
  DR.Simplicial.hochschild (X:=originalHochSideMC31 P .fixed W)
    (originalHochSidePointEquiv31 P .fixed W) (originalHochSideArc31 P .fixed W)

def originalOddHochMCModel31 (P : Palette k I) (W : ℕ) :
    DR.Simplicial.Model (DR.arrays P .odd (W:ℤ)) (originalHochSideMC31 P .odd W) :=
  DR.Simplicial.hochschild (X:=originalHochSideMC31 P .odd W)
    (originalHochSidePointEquiv31 P .odd W) (originalHochSideArc31 P .odd W)

#print axioms originalHochSide_endpoint_iff31
#print axioms originalHochSide_levels_iff31
#print axioms originalFixedHochMCModel31
#print axioms originalOddHochMCModel31

end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
