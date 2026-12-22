import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! Transfer invertibility along a supplied actual naturality square in
the same fixed original H⁰ table; no old target inverse is used. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
universe u v w a b
variable {k : Type u} [Field k] {S : Type w} (L : Table.{u,v,w} k S)
variable {A : Type a} [CategoryTheory.Category.{b} A]
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

theorem originalHZero_invertibleOfSquare31
    (F G : A ⥤ OriginalHZeroObj31 L) {x y : A} (f : x ⟶ y)
    (eX : F.obj x ≅ G.obj x) (eY : F.obj y ≅ G.obj y)
    (square : F.map f ≫ eY.hom = eX.hom ≫ G.map f)
    (hF : IsIso (F.map f)) :
    L.Invertible (show L.Hom (G.obj x).val (G.obj y).val 0 from G.map f) := by
  letI : IsIso (F.map f) := hF
  let iso : G.obj x ≅ G.obj y := eX.symm.trans ((asIso (F.map f)).trans eY)
  have hi : iso.hom = G.map f := by
    change eX.inv ≫ (F.map f ≫ eY.hom) = G.map f
    rw [square, ← Category.assoc, eX.inv_hom_id, Category.id_comp]
  exact ⟨iso.inv, hi ▸ iso.hom_inv_id, hi ▸ iso.inv_hom_id⟩

#print axioms originalHZero_invertibleOfSquare31
end HigherReconstruction.PointRecovery.Morita.Table
end
