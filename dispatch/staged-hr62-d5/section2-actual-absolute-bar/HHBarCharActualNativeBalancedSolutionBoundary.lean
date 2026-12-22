import HigherReconstruction.HHBarCharActualNativeBalancedSolutionHomotopy

/-! Read the actual degree-minus-one Solution homotopy as a native
degree-zero boundary, transporting the differential's index explicitly. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched.Solution

open DiagonalRight DiagonalTower DiagonalWeights
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
  {P M N : ModuleR Q} {r : Natural P N} {p : Natural M N}

private theorem atD_hom_apply (i j : ℤ) (e : i+1=j) (v : (maps P N).X i)
    (X : Q.Obj) {q t : ℤ} (a : j+q=t) (x : (P.c X).X q) :
    (atD (maps P N) i j e v).val X q t ⟨a⟩ x =
      ((maps P N).d i v).val X q t ⟨by omega⟩ x := by
  subst j
  rfl

theorem nativeBalancedHomotopy_boundary (σ : Solution r p) :
    atD (maps P N) (-1) 0 (by omega) (nativeBalancedHomotopy σ) =
      closedMap r - closedMap (p.comp σ.lift) := by
  apply graded_ext
  intro X q t e z
  obtain ⟨rfl⟩ : q=t := by omega
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, q=j+1 := ⟨q-1,by omega⟩
  calc
    _ = ((maps P N).d (-1) (nativeBalancedHomotopy σ)).val X (j+1) (j+1)
        ⟨by omega⟩ z :=
      atD_hom_apply (-1) 0 (by omega) (nativeBalancedHomotopy σ) X (zero_add (j+1)) z
    _ = (r.atObj X).app (j+1) z - (p.atObj X).app (j+1) ((σ.lift.atObj X).app (j+1) z) :=
      nativeBalancedHomotopy_d_apply σ X j z
    _ = _ := rfl

#print axioms nativeBalancedHomotopy_boundary
end HigherReconstruction.DiagonalEnriched.Solution
