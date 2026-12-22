import HigherReconstruction.LQProof
import HigherReconstruction.HHBarCharRaw

/-! A strictly unital same-object suspended bar functor, read on the
original mixed Hom coordinates. No rectification or UnitData axiom. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable

open PointRecovery PointRecovery.Morita DiagonalEnriched DiagonalClasses
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct

variable {k A O : Type} [Field k] {H : Incidence A O} {g : A → ℤ}
  {u : O → A} {m : Ops k A}
  {C : Category.{0,0,1} k} {objects : O → C.Obj}

set_option maxHeartbeats 1200000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 150000

/-- The original coefficient-array coordinates of the actual functor
are totalized by zero away from nonempty composable words. Reading in
the one homogeneous target cell and encoding back loses no information. -/
private theorem nativeCOSReadEncode21 (D : Grid C objects)
    (F : List A → Letters k D.Key)
    (tag : ∀ {i j : O} {w : List A}, H.Path i j w → w ≠ [] →
      D.supported i j (degree g w+1) (F w))
    (off : ∀ w, (¬ ∃ i j, H.Path i j w ∧ w ≠ []) → F w = 0) :
    encode D (fun w i j _ _ => D.read i j (degree g w+1) (F w) :
      HomRows H g C objects) = F := by
  classical
  funext w
  by_cases ex : ∃ i j, H.Path i j w ∧ w ≠ []
  · obtain ⟨i,j,p,ne⟩ := ex
    rw [encode_on D _ p ne]
    exact D.put_read (tag p ne)
  · rw [encode,dif_neg ex,off w ex]

/-- Use the genuine COS rho on the supplied original small category.
F are the suspended Taylor coordinates of rho, rho1 its ordinary
homogeneous first chain map. Each field refers to that same functor;
dg is the full tensor-level equality on actual composable inputs,
not the desired one-letter Rows field. No second one-object envelope,
quasi of a newly chosen map, or UnitData hypothesis occurs. -/
def actualCOSBarUnitToOriginalGrid21 (D : Grid C objects)
    (W : Objectwise H g u m) (F : List A → Letters k D.Key)
    (tag : ∀ {i j : O} {w : List A}, H.Path i j w → w ≠ [] →
      D.supported i j (degree g w+1) (F w))
    (off : ∀ w, (¬ ∃ i j, H.Path i j w ∧ w ≠ []) → F w = 0)
    (onId : ∀ i, F [u i] = D.put i i 0 (C.dg.id (objects i)))
    (onDegenerate : ∀ {i j : O} {w : List A}, H.Path i j w → w ≠ [] →
      (∃ x, u x ∈ w) → w.length ≠ 1 → F w = 0)
    (dg : ∀ {i j : O} {w : List A}, H.Path i j w → w ≠ [] →
      (expand F) (insertionBar g (-m) (word w)) =
        insertionBar D.g (-D.raw) (expand F (word w)))
    (rho1 : ∀ i j : O,
      _root_.HigherReconstruction.DiagonalTower.Chain (zeroCode k (labels H g i j)) (C.dg.hom (objects j) (objects i)))
    (rho1_read : ∀ i j n (v : (zeroCode k (labels H g i j)).X n),
      unary F (mixed H i j v.val) = D.put i j n ((rho1 i j).app n v))
    (rho1_quasi : ∀ i j, _root_.HigherReconstruction.DiagonalTower.Quasi (rho1 i j)) :
    UnitData D W := by
  classical
  let f : HomRows H g C objects := fun w i j _ _ =>
    D.read i j (degree g w+1) (F w)
  have hf : encode D f = F := nativeCOSReadEncode21 D F tag off
  have hrows : Rows H g m D.raw (encode D f) := by
    rw [hf]
    apply (rows_neg_iff (H:=H) (g:=g) (m:=m) (n:=D.raw) (F:=F)).mp
    intro i j w path ne
    have z := congrArg (fun v : Words k D.Key => corestrict v) (dg path ne)
    change (corestrict.comp (expand F)) (insertionBar g (-m) (word w)) =
      (corestrict.comp (insertionBar D.g (-D.raw))) (expand F (word w)) at z
    simpa only [BarVariation.corestrict_expand, BarNormalizedDefect.corestrict_insertion] using z
  refine ⟨f, ?_, ?_, hrows, ?_⟩
  · intro i
    rw [hf]
    exact onId i
  · intro w i j path ne hu hn
    change D.read i j (degree g w+1) (F w) = 0
    rw [onDegenerate path ne hu hn,map_zero]
  · intro i j
    have hcomp : (firstChain D f W hrows i j).app = (rho1 i j).app := by
      funext n
      apply LinearMap.ext
      intro v
      change D.read i j n (unary (encode D f) (mixed H i j v.val)) = _
      rw [hf,rho1_read,D.read_put]
    have hext : ∀ (p q : _root_.HigherReconstruction.DiagonalTower.Chain (zeroCode k (labels H g i j))
          (C.dg.hom (objects j) (objects i))), p.app = q.app → p = q := by
      rintro ⟨p,hp⟩ ⟨q,hq⟩ e
      cases e
      rfl
    rw [hext _ _ hcomp]
    exact rho1_quasi i j

#print axioms actualCOSBarUnitToOriginalGrid21
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
end
