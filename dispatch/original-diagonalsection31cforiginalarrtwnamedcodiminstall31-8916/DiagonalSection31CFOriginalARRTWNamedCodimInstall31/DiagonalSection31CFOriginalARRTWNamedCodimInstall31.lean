import HigherReconstruction.DiagonalSection31CFOriginalARRTWLiteralRetainedPathOrder31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWOpenDoubleReadConfig31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCodimPhaseFromGraft31

/-! Degree-k phase germs of the actual ordered Codim arcs on a named
ARRTW chart, without assuming the original phases or a compact chart
installation for the entire canonical closure. Its genuine smooth
labelled positions/radii and strict reinsertion still belong to the
published chart. At k=2 all data match the local Stokes input. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open FaceCensus

variable {b n : ℕ} {G : Codim b n}

theorem cf31ARRTWOriginalNamedCodimInstall31 {k : WithTop ℕ∞}
    (F : Finset (Finset (CFDoubleLabels31 b n)))
    (root : (Finset.univ : Finset (CFDoubleLabels31 b n)) ∈ F)
    (singletons : ∀ i : CFDoubleLabels31 b n, {i} ∈ F)
    (laminar : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y)
    (C : Finset (Slot b n)) (N : Set (Chart ℝ b n)) (hN : IsOpen N)
    (y₀ : Chart ℝ b n) (hy₀ : y₀ ∈ N)
    (a : Finset (CFDoubleLabels31 b n) → CF31ARRTWGraftCoordinate31 b n)
    (smooth : ∀ B ∈ F, ContDiffOn ℝ k (a B).1 N ∧ ContDiffOn ℝ k (a B).2 N)
    (active : ∀ B ∈ F, 1 < B.card → B ≠ Finset.univ → (a B).2 y₀ = 0)
    (apart : ∀ B ∈ F, ∀ J ∈ cf31ARRTWOriginalChildren31 F B,
      ∀ K ∈ cf31ARRTWOriginalChildren31 F B, J ≠ K → (a J).1 y₀ ≠ (a K).1 y₀)
    (raw : CF31ARRTWOriginalStrict31 C N → CF31ARRTWOriginalOpenDouble31 b n)
    (positive : ∀ (y : CF31ARRTWOriginalStrict31 C N) (B : Finset (CFDoubleLabels31 b n)) (_ : B ∈ F),
      0 < (a B).2 y.val.val)
    (graft : ∀ y i, (raw y).val i =
      cf31GraftPath (((cf31ARRTWOriginalLeafPath31 F i).map a).map
        (fun q => (q.1 y.val.val,q.2 y.val.val))) 0) :
    ∃ (O : Set (Chart ℝ b n)) (hON : O ⊆ N)
      (κ : CF31ARRTWOriginalRelative31 C O → cf31ARRTWOpenEllipsoidClosure31 b n)
      (Θ : ↥G.arcs → Chart ℝ b n → ℝ × ℝ),
      IsOpen O ∧ y₀ ∈ O ∧ Continuous κ ∧
      (∀ y : CF31ARRTWOriginalStrict31 C O, (κ y.val).val = cf31ARRTWOpenEllipsoid31
          (cf31ARRTWOriginalOpenDouble_toConfig31
            (raw (cf31ARRTWOriginalStrictRestrict31 C hON y)))) ∧
      ∀ e, ContDiffOn ℝ k (Θ e) O ∧
        ∀ y : CF31ARRTWOriginalRelative31 C O,
          Θ e y.val = cf31ARRTWOriginalCodimPhase31 e (κ y).val ∧ radius (Θ e y.val) = 1 := by
  classical
  have h (S : CF31ARRTWRetainedSubset31 b n) :=
    cf31ARRTWOriginalRetainedPaths_packetOrder31 F root singletons laminar N y₀ a smooth active apart S
  let c (S : CF31ARRTWRetainedSubset31 b n) := Classical.choose (h S)
  let Z (S : CF31ARRTWRetainedSubset31 b n) := Classical.choose (Classical.choose_spec (h S))
  have spec (S : CF31ARRTWRetainedSubset31 b n) := Classical.choose_spec (Classical.choose_spec (h S))
  have hZ (S : CF31ARRTWRetainedSubset31 b n) : cf31ARRTWRetainedGraftLocal_at31 k S (Z S) N y₀ :=
    ⟨(spec S).2.2.2,(spec S).2.2.1⟩
  obtain ⟨A⟩ := cf31ARRTWOriginalShapeNeighborhood_exists31 k N hN y₀ hy₀ Z hZ
  let U (y : CF31ARRTWOriginalStrict31 C N) := cf31ARRTWOriginalOpenDouble_toConfig31 (raw y)
  let common (S : CF31ARRTWRetainedSubset31 b n) (y : Chart ℝ b n) : List CF31MagnifyingStep :=
    (c S).map (fun q => (q.1 y,q.2 y))
  have hp (y : CF31ARRTWOriginalStrict31 C N) (S : CF31ARRTWRetainedSubset31 b n) :
      ∀ g ∈ common S y.val.val, 0 < g.2 := by
    intro g hg
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    obtain ⟨B,hB,rfl⟩ := (spec S).2.1 f hf
    exact positive y B hB
  have he (y : CF31ARRTWOriginalStrict31 C N) (S : CF31ARRTWRetainedSubset31 b n) (i : ↥S.val) :
      cf31DoubleOpenPoint (U y) i.val =
        cf31GraftPath (common S y.val.val ++ (Z S i.val).map (fun a => (a.1 y.val.val,a.2 y.val.val))) 0 := by
    have e : ((cf31ARRTWOriginalLeafPath31 F i.val).map a) = c S ++ Z S i.val :=
      (spec S).1 i.val i.property
    calc
      _ = (raw y).val i.val := congrFun (cf31ARRTWOriginalOpenDouble_roundtrip31 (raw y)) i.val
      _ = cf31GraftPath (((cf31ARRTWOriginalLeafPath31 F i.val).map a).map
          (fun q => (q.1 y.val.val,q.2 y.val.val))) 0 := graft y i.val
      _ = _ := by
        rw [e,List.map_append]
        rfl
  let I : CF31ARRTWOriginalGraftIngress31 C N Z := ⟨U,common,hp,he⟩
  obtain ⟨L,Θ,hΘ⟩ := cf31ARRTWOriginalCodimPhaseFromGraft31 (G:=G) A I
  exact ⟨A.O,A.subset_N,L.κ,Θ,A.isOpen_O,A.center_mem,L.continuous_κ,L.open_read,hΘ⟩

#print axioms cf31ARRTWOriginalNamedCodimInstall31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
