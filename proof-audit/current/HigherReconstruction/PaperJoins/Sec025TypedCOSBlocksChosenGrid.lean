import HigherReconstruction.PaperJoins.Sec025OriginalManyCOSAdapter
import HigherReconstruction.DiagonalSelectedTwSmallYoneda

/- One source A_q at a time. The real forward, same-object bar functor
lands in one DG category. Its homogeneous cobar blocks determine the
grid tags, off-path totalization, and the encoded singleton mark. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open PointRecovery.Morita DiagonalEnriched DiagonalTower Characteristic.Unfold
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ}
  {u : O → A} {m : Ops k A} {C : Category.{0,0,1} k} {objects : O → C.Obj}

/-- Given the ORIGINAL typed components of the actual enveloping-unit
bar morphism, its actual first maps and Homwise quasi, choose the full
labelled DG table. No UnitData or reverse transfer is a hypothesis.
The dg argument is the forward tensor-level chain law, not Rows. -/
theorem typedCOSBlocks_chosenGrid21 (W : Objectwise H g u m)
    (f : HomRows H g C objects)
    (higher : ∀ (w : List A) (i j : O) (p : H.Path i j w) (ne : w ≠ []),
      (∃ t, u t ∈ w) → w.length ≠ 1 → f w i j p ne = 0)
    (dg : ∀ {i j : O} {w : List A}, H.Path i j w → w ≠ [] →
      (expand (encode (FiniteTw.choose C objects) f)) (insertionBar g (-m) (word w)) =
        insertionBar (FiniteTw.choose C objects).g (-(FiniteTw.choose C objects).raw)
          (expand (encode (FiniteTw.choose C objects) f) (word w)))
    (rho : ∀ i j : O, _root_.HigherReconstruction.DiagonalTower.Chain
      (zeroCode k (labels H g i j)) (C.dg.hom (objects j) (objects i)))
    (one : ∀ i, (rho i i).app 0 (unitCell _ (W.corner_unit i) (W.corner_unit_degree i)) =
      C.dg.id (objects i))
    (single : ∀ i j n (v : (zeroCode k (labels H g i j)).X n),
      firstMap (FiniteTw.choose C objects) f i j n v = (rho i j).app n v)
    (hq : ∀ i j, _root_.HigherReconstruction.DiagonalTower.Quasi (rho i j)) :
    Nonempty (UnitData (Confine.grid (C.dg.full objects)) W) := by
  classical
  let D := FiniteTw.choose C objects
  have tag : ∀ {i j : O} {w : List A}, H.Path i j w → w ≠ [] →
      D.supported i j (degree g w+1) (encode D f w) := by
    intro i j w p ne
    rw [encode_on D f p ne]
    intro a ha
    exact placed_grid D _ a ha
  have off : ∀ w, (¬ ∃ i j, H.Path i j w ∧ w ≠ []) → encode D f w = 0 := by
    intro w h
    simp only [encode,dif_neg h]
  have hr : ∀ i j n (v : (zeroCode k (labels H g i j)).X n),
      unary (encode D f) (mixed H i j v.val) = D.put i j n ((rho i j).app n v) := by
    intro i j n v
    exact (first_put D f i j n v).trans (congrArg (D.put i j n) (single i j n v))
  have onId : ∀ i, encode D f [u i] = D.put i i 0 (C.dg.id (objects i)) := by
    intro i
    let e : (zeroCode k (labels H g i i)).X 0 :=
      unitCell _ (W.corner_unit i) (W.corner_unit_degree i)
    have he := hr i i 0 e
    change unary (encode D f) (mixed H i i (Finsupp.single (W.corner_unit i) 1)) =
      D.put i i 0 ((rho i i).app 0 e) at he
    rw [mixed,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,unary_single] at he
    exact he.trans (congrArg (D.put i i 0) (one i))
  have zeroHigher : ∀ {i j : O} {w : List A}, H.Path i j w → w ≠ [] →
      (∃ t, u t ∈ w) → w.length ≠ 1 → encode D f w = 0 := by
    intro i j w p ne hu hn
    rw [encode_on D f p ne,higher w i j p ne hu hn,map_zero]
  exact ⟨Confine.data
    (actualCOSBarUnitToOriginalGrid21 D W (encode D f) tag off onId zeroHigher dg rho hr hq)⟩

#print axioms typedCOSBlocks_chosenGrid21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end