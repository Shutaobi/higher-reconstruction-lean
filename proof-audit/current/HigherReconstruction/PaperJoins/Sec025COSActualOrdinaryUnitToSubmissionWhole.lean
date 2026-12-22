import HigherReconstruction.PaperJoins.Sec025COSOrdinaryRhoChosenGridSingleton
import HigherReconstruction.PaperJoins.Sec025COSActualVertexwisePhysicalFunctor

/-! Consume the single ordinary COS homwise cycle map and higher components.
No native UnitData, dg equality on all words, or quasi of an unrelated
comparison is a hypothesis. The named external quasi is about r itself. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
open PointRecovery PointRecovery.Morita DiagonalTower DiagonalClasses DiagonalEnriched
open Characteristic.Unfold BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ}
  {u : O → A} {m : Ops k A} {C : Category.{0,0,1} k} {objects : O → C.Obj}

def originalCOS_externalUnaryChain21
    (r : ∀ (i j : O) (n : ℤ), (zeroCode k (labels H g i j)).X n →ₗ[k]
      cycles (C.dg.hom (objects j) (objects i)) n) (i j : O) :
    Chain (zeroCode k (labels H g i j)) (C.dg.hom (objects j) (objects i)) where
  app n := (cycles (C.dg.hom (objects j) (objects i)) n).subtype.comp (r i j n)
  comm n v := ((r i j n v).property).trans (map_zero _).symm

def originalCOS_typedUnitData21 (D : Grid C objects) (W : Objectwise H g u m)
    (r : ∀ (i j : O) (n : ℤ), (zeroCode k (labels H g i j)).X n →ₗ[k]
      cycles (C.dg.hom (objects j) (objects i)) n)
    (T : OriginalOrdinaryHigher21 H g C objects)
    (rho : PhysicalPositiveRho21 k H D.inc)
    (first : ∀ {i j : O} {w : List A}, H.Path i j w → w ≠ [] →
      corestrict (actualCOSPhysicalOutput21 H D.inc rho w) = encode D (actualOrdinaryCOSRows21 r T) w)
    (chain : ∀ i j, (rho i j).comp (actualPositiveSignedBar21 H g m i j) =
      (actualPositiveSignedBar21 D.inc D.g D.raw i j).comp (rho i j))
    (coal : ∀ i j, (actualCOSColoredCoproduct21 k D.inc i j).comp (rho i j) =
      (actualCOSColoredCutMap21 H D.inc rho i j).comp (actualCOSColoredCoproduct21 k H i j))
    (unit : ∀ i, (r i i 0 (unitCell _ (W.corner_unit i) (W.corner_unit_degree i))).val =
      C.dg.id (objects i))
    (higher : ∀ (w : List A) (i j : O) (p : H.Path i j w) (len : 2 ≤ w.length),
      (∃ x, u x ∈ w) → T w i j p len = 0)
    (quasi : ∀ i j, Quasi (originalCOS_externalUnaryChain21 r i j)) : UnitData D W := by
  let f := actualOrdinaryCOSRows21 r T
  have rows : Rows H g m D.raw (encode D f) := by
    apply (rows_neg_iff (H:=H) (g:=g) (m:=m) (n:=D.raw) (F:=encode D f)).mp
    intro i j w p ne
    have eq := congrArg (fun v : Words k D.Key => corestrict v)
      (actualCOS_dg_from_same_vertexwise_codata21 D W f rho first chain coal p ne)
    change (corestrict.comp (expand (encode D f))) (insertionBar g (-m) (word w)) =
      (corestrict.comp (insertionBar D.g (-D.raw))) (expand (encode D f) (word w)) at eq
    simpa only [BarVariation.corestrict_expand, BarNormalizedDefect.corestrict_insertion] using eq
  refine ⟨f, ?_, actualOrdinaryCOS_higherUnit21 r T higher, rows, ?_⟩
  · intro i
    let v : (zeroCode k (labels H g i i)).X 0 := unitCell _ (W.corner_unit i) (W.corner_unit_degree i)
    have z := actualOrdinaryCOS_rho1_read21 r T D i i 0 v
    change unary (encode D f) (mixed H i i (Finsupp.single (W.corner_unit i) 1)) =
      D.put i i 0 ((r i i 0 v).val) at z
    rw [mixed,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,unary_single] at z
    exact z.trans (congrArg (D.put i i 0) (unit i))
  · intro i j
    have app : (firstChain D f W rows i j).app = (originalCOS_externalUnaryChain21 r i j).app := by
      funext n
      apply LinearMap.ext
      intro v
      have eq := actualOrdinaryCOS_rho1_read21 r T D i j n v
      change D.read i j n (unary (encode D f) (mixed H i j v.val)) = (r i j n v).val
      exact (congrArg (D.read i j n) eq).trans (D.read_put i j n _)
    have ext : ∀ (p q : Chain (zeroCode k (labels H g i j)) (C.dg.hom (objects j) (objects i))),
        p.app = q.app → p = q := by
      rintro ⟨p,hp⟩ ⟨q,hq⟩ e
      cases e
      rfl
    rw [ext _ _ app]
    exact quasi i j

#print axioms originalCOS_externalUnaryChain21
#print axioms originalCOS_typedUnitData21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end