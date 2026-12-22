import HigherReconstruction.HHBarCharActualCovariantConeProjections
import HigherReconstruction.DiagonalEnrichedLeibniz

/-! Covariant graded maps to and from the two literal cells of the
actual cone; adjunction of the differential is a separate step. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched
open DiagonalRight DiagonalTower DiagonalWeights

universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
variable {P M N : ModuleR Q} (f : Natural M N)

private def conePostLinear {U V : ModuleR Q} {n m t : ℤ}
    (e : n+m=t) (a : (maps U V).X n) : (maps P U).X m →ₗ[Λ] (maps P V).X t where
  toFun := times e a
  map_add' := times_add e a
  map_smul' c z := by
    apply graded_ext
    intro X q b h x
    exact map_smul (a.val X (m+q) b ⟨by omega⟩) c (z.val X q (m+q) ⟨rfl⟩ x)

def actualCovariantConeSplit (m : ℤ) :
    (maps P (coneOf f)).X m →ₗ[Λ] ((maps P N).X m × (maps P M).X (m+1)) :=
  (conePostLinear (zero_add m) (actualCovariantConeFront f)).prod
    (conePostLinear (show 1+m=m+1 by omega) (actualCovariantConeBack f))

def actualCovariantConeJoin (m : ℤ) :
    ((maps P N).X m × (maps P M).X (m+1)) →ₗ[Λ] (maps P (coneOf f)).X m :=
  (conePostLinear (zero_add m) (closedMap (Cells.fst f))).coprod
    (conePostLinear (show -1+(m+1)=m by omega) (Cells.snd f))

theorem actualCovariantConeSplit_first {m q t : ℤ} (z : (maps P (coneOf f)).X m)
    (X : Q.Obj) (e : m+q=t) (x : (P.c X).X q) :
    ((actualCovariantConeSplit f m z).1).val X q t ⟨e⟩ x = (z.val X q t ⟨e⟩ x).1 := by
  change (times (zero_add m) (actualCovariantConeFront f) z).val X q t ⟨e⟩ x = _
  rw [times_at _ _ _ X e e,actualCovariantConeFront_at]

theorem actualCovariantConeSplit_second {m q t : ℤ} (z : (maps P (coneOf f)).X m)
    (X : Q.Obj) (e : m+q=t) (x : (P.c X).X q) :
    ((actualCovariantConeSplit f m z).2).val X q (t+1) ⟨shifted e⟩ x =
      (z.val X q t ⟨e⟩ x).2 := by
  change (times (show 1+m=m+1 by omega) (actualCovariantConeBack f) z).val
    X q (t+1) ⟨shifted e⟩ x = _
  rw [times_at _ _ _ X (shifted e) e,actualCovariantConeBack_at]

theorem actualCovariantConeJoin_at {m q t : ℤ} (a : (maps P N).X m) (b : (maps P M).X (m+1))
    (X : Q.Obj) (e : m+q=t) (x : (P.c X).X q) :
    (actualCovariantConeJoin f m (a,b)).val X q t ⟨e⟩ x =
      (a.val X q t ⟨e⟩ x,b.val X q (t+1) ⟨shifted e⟩ x) := by
  change (times (zero_add m) (closedMap (Cells.fst f)) a).val X q t ⟨e⟩ x +
    (times (show -1+(m+1)=m by omega) (Cells.snd f) b).val X q t ⟨e⟩ x = _
  rw [times_at _ _ _ X e e,times_at _ _ _ X e (shifted e)]
  change (a.val X q t ⟨e⟩ x,(0 : (M.c X).X (t+1))) +
    (show (N.c X).X t × (M.c X).X (t+1) from
      Cells.sndApp f X (t+1) t (by omega) (b.val X q (t+1) ⟨shifted e⟩ x)) = _
  rw [Cells.sndApp_eq]
  exact Prod.ext (add_zero _) (zero_add _)

#print axioms actualCovariantConeSplit_first
#print axioms actualCovariantConeSplit_second
#print axioms actualCovariantConeJoin_at
end HigherReconstruction.DiagonalEnriched
