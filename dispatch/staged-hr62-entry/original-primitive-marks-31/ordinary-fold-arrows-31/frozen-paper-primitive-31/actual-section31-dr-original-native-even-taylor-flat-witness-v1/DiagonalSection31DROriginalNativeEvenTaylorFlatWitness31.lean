import HigherReconstruction.DiagonalSection31DROriginalPolyOmegaOneModel31
import HigherReconstruction.DiagonalSection31DROriginalHochEvenOmegaOneArc31
import HigherReconstruction.DiagonalSection31DROriginalNativeTaylorFlatMap31
import HigherReconstruction.DiagonalSection31DROriginalMcMapPoint31

/-! Restrict the homotopy inverse on the actual compatible-window even
Taylor arrow to the already checked original source and target sketches.
The inverse is never transported onto a distinct arrow. Its existence is
the external Dolgushev–Rogers conclusion, not a claim of this module. -/
noncomputable section

namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR.Simplicial

private def arcThroughNaturalEquiv31 {X Y : SetData}
    (E : ∀ n, X.obj n ≃ Y.obj n)
    (hE : ∀ {n m} (u : Delta n m) (x : X.obj m),
      Y.pull u (E m x) = E n (X.pull u x))
    (u v : X.obj 0) : X.Arc u v ≃ Y.Arc (E 0 u) (E 0 v) where
  toFun z := ⟨E 1 z.val,
    (hE (vertex 1) z.val).trans (congrArg (E 0) z.property.1),
    (hE (vertex 0) z.val).trans (congrArg (E 0) z.property.2)⟩
  invFun z := by
    let a : X.obj 1 := (E 1).symm z.val
    have ha : E 1 a = z.val := (E 1).apply_symm_apply z.val
    refine ⟨a, ?_, ?_⟩
    · apply (E 0).injective
      exact ((hE (vertex 1) a).symm.trans (congrArg (Y.pull (vertex 1)) ha)).trans
        z.property.1
    · apply (E 0).injective
      exact ((hE (vertex 0) a).symm.trans (congrArg (Y.pull (vertex 0)) ha)).trans
        z.property.2
  left_inv z := Subtype.ext ((E 1).symm_apply_apply z.val)
  right_inv z := Subtype.ext ((E 1).apply_symm_apply z.val)

private def modelThroughNaturalEquiv31 {S : Sketch} {X Y : SetData}
    (a : Model S X) (E : ∀ n, X.obj n ≃ Y.obj n)
    (hE : ∀ {n m} (u : Delta n m) (x : X.obj m),
      Y.pull u (E m x) = E n (X.pull u x)) : Model S Y where
  pts := a.pts.trans (E 0)
  lines u v := (a.lines u v).trans (arcThroughNaturalEquiv31 E hE (a.pts u) (a.pts v))

private theorem witnessOfFlatModels31 {S T : Sketch} {X Y X' Y' : SetData}
    (a : Model S X) (b : Model T Y)
    (E : ∀ n, X.obj n ≃ X'.obj n) (F : ∀ n, Y.obj n ≃ Y'.obj n)
    (hE : ∀ {n m} (u : Delta n m) (x : X.obj m), X'.pull u (E m x) = E n (X.pull u x))
    (hF : ∀ {n m} (u : Delta n m) (y : Y.obj m), Y'.pull u (F m y) = F n (Y.pull u y))
    (g : S.V → T.V) (f : Map X' Y')
    (hv : ∀ x, F 0 (b.pts (g x)) = f.app 0 (E 0 (a.pts x)))
    (hi : Nonempty (Inverse f)) : Nonempty (Witness (S:=S) (T:=T) g) := by
  obtain ⟨inv⟩ := hi
  exact ⟨⟨X', Y', modelThroughNaturalEquiv31 a E hE, modelThroughNaturalEquiv31 b F hF,
    f, inv, hv⟩⟩

end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR.Simplicial

namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex

open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open DR.Simplicial

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
  {P : Palette k I} {W : ℕ}

/-- The accepted Ω₀ and Ω₁ identifications give the original weighted
and even models for this actual all-simplex Taylor arrow. The only
existence input is the inverse on that exact arrow as in DR Thm. 2.2. -/
theorem nativeEvenTaylorFlatWitness31 (o : Weight.Labels I) (T : Series P W)
    (hs : Swap T) (hc : Core T o)
    (hDR : Nonempty (Inverse (nativeTaylorFlatMap31 o T hs hc))) :
    Nonempty (Witness (S:=DR.weighted k o W) (T:=DR.arrays P .even (W:ℤ))
      (DR.push T hs hc)) := by
  let A := polyOps k o W
  let B := hochOps P W
  let X : SetData := polyMC k o W
  let Y : SetData := hochMC P W
  let X' : SetData := A.flatMCSet31
  let Y' : SetData := B.flatMCSet31
  let E (n : ℕ) : X.obj n ≃ X'.obj n := A.completedMC n
  let F (n : ℕ) : Y.obj n ≃ Y'.obj n := B.completedMC n
  let a : Model (DR.weighted k o W) X := nativePolyMCModel31 o W
  let b : Model (DR.arrays P .even (W:ℤ)) Y :=
    DR.Simplicial.hochschild (X:=Y) (nativeHochEvenPointEquiv31 P W)
      (nativeHochEvenOmegaOneEquiv31 P W)
  let f : Map X Y := mcMap o T hs hc
  let f' : Map X' Y' := nativeTaylorFlatMap31 o T hs hc
  have hv (u : Left o W k) : F 0 (b.pts (DR.push T hs hc u)) = f'.app 0 (E 0 (a.pts u)) := by
    let x : X.obj 0 := nativePolyPointEquiv31 o W u
    let y : Y.obj 0 := nativeHochEvenPointEquiv31 P W (DR.push T hs hc u)
    have h : f.app 0 x = y := nativeMcMapPoint_eq31 o T hs hc u
    have hx : (E 0).symm (E 0 x) = x := (E 0).symm_apply_apply x
    change F 0 y = F 0 (f.app 0 ((E 0).symm (E 0 x)))
    exact congrArg (F 0) (h.symm.trans (congrArg (f.app 0) hx.symm))
  exact witnessOfFlatModels31 a b E F
    (fun u x => (A.flatMCCompare31).natural u x)
    (fun u y => (B.flatMCCompare31).natural u y) (DR.push T hs hc) f' hv hDR

#print axioms nativeEvenTaylorFlatWitness31

end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
