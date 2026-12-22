import HigherReconstruction.LMYoneda
/-! The exact whole-row formula in the perfect target. The unary
component in each correction is the same marked map used for both
dg endomorphism comparisons. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open PointRecovery.Morita DiagonalTower DiagonalEnriched
open scoped Classical TensorProduct
variable {k A O : Type} [Field k] {M : Category.{0,0,1} k} {X : O → M.Obj} {N : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 6100


variable {H : Incidence A O} {g : A → ℤ} {u : O → A} {m : Ops k A}
    {W : Objectwise H g u m} {C : Category.{0,0,1} k} {objects : O → C.Obj}
    {U : UniversalFamily g u m W C objects}
    {D : Grid C objects}

namespace Whole
variable (P : Whole D U) (Y : C.dg.Embedding M.dg) (L : Layout O N) (a : Fin 4)
    (δ : Mat k A N)

local notation "slot" => L.atSlot a
local notation "Yslot" => Y.obj ∘ objects ∘ L.atSlot a

theorem opened (z : Lifted L a P.F D.inc D.g D.raw δ)
    (i : Fin N) (S : List (Fin N)) (cut : List.IsSuffix (i::S) (active L a))
    (j : Fin N) :
    P.yoneda Y L a δ i j =
    (Y.arrow.f (objects (slot j)) (objects (slot i))).app 1
      (D.read (slot i) (slot j) 1 (onRow P.F (keep S δ) (offRow δ i S) j)) := by
  rw [← z.attach i S cut,adj S (image P.F δ) i (suffix_closed z.typed z.upper (i::S) cut)
    z.upper j]
  rfl

theorem tails (d : TwoGeneration k A N) (diagram : L.Diagram H d)
    (valid : d.Valid m g (fun _ => 0)) :
    Lifted L a P.F D.inc D.g D.raw (d.twist a) :=
  transfer P.chain W.minimal.empty rfl P.typed P.grade (valid.strictly a)
    (diagram.twists a) (valid.twist_grade a) (valid.mc a)

theorem mark (x : O) :
    (Y.arrow.f (objects x) (objects x)).app 0 (D.read x x 0 (P.F [u x])) =
      M.dg.id (Y.obj (objects x)) := by
  rw [P.id,D.read_put]
  exact Y.arrow.one _

#print axioms opened
#print axioms tails
#print axioms mark
end Whole

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
