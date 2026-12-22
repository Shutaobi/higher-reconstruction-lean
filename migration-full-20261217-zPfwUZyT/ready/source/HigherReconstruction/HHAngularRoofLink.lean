import HigherReconstruction.HHBarCFEnds
import HigherReconstruction.OddRoofEven
/-! The §3.1 crossover. These statements retain the actual scalar and
GL chosen by the unary part; no marked Laurent variable is supplied. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
universe u v z z'
variable {k : Type u} {I J : Type v} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CharZero k]
set_option maxHeartbeats 1250000
namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LinearRoof
open Graph.Angular DiagonalMixed
variable (T : Palette k I) (R : Palette k J)
  (N : Graph.Network T) (Y : Graph.Network R) (M : ℤ)

def Linked (L : Unary.Strict (evenWeights k I) (evenWeights k J)) : Prop :=
  let target := Unary.Taylor.transfer (Unary.Taylor.linear T.evenFrame R.evenFrame L) (evenPoint R Y)
  L.e.symm (Unary.U k J) = ((evenScalar L)⁻¹).val • Unary.U k I ∧
    (∀ v, L.e.symm (sectionOne v) = sectionOne ((evenGL L).symm v)) ∧
    Joined T .even M (evenPoint T N) target

def Signed (L : Unary.Strict (oddWeights k I) (oddWeights k J)) : Prop :=
  let B := downstairs L
  let target := Unary.Taylor.transfer (Unary.Taylor.linear T.evenFrame R.evenFrame B) (evenPoint R Y)
  evenGL B = oddGL L ∧ evenScalar B = (lambda L)^2 ∧
    L.e.symm (Q k J) = ((lambda L)⁻¹).val • Q k I ∧
    B.e.symm (Unary.U k J) = ((lambda L)⁻¹).val^2 • Unary.U k I ∧
    (∀ v, B.e.symm (sectionOne v) = sectionOne ((oddGL L).symm v)) ∧
    restrict T (Unary.Taylor.transfer (up L T R) (oddPoint R Y)) = target ∧
    Joined T .even M (evenPoint T N) target

theorem Signed.link {T : Palette k I} {R : Palette k J}
    {N : Graph.Network T} {Y : Graph.Network R} {M : ℤ}
    {L : Unary.Strict (oddWeights k I) (oddWeights k J)}
    (s : Signed T R N Y M L) :
    Linked T R N Y M (downstairs L) :=
  ⟨(even_formula (downstairs L)).2.2.2,(even_formula (downstairs L)).2.1,
    s.2.2.2.2.2.2⟩

/-- Any strict unmarked bar comparison, without a coalgebra inverse supplied
on generators. Only the odd case uses the filtered DR component theorem. -/
theorem linked_route {d : Bool}
    (q : Graph.StrictRoute (T.u,0) (R.u,0) (Unfold.wt d T.g) (Unfold.wt d R.g)
      (operations T N d) (operations R Y d))
    (dr : d = true → DRComponentInput k I)
    (large : 3*((Fintype.card I:ℤ)+1) < M) (sq : ParitySquare T N)
    (a : ∀ (_ : d = false), Unary.Taylor.Input T.evenFrame R.evenFrame q.arrow.terms
      (operations T N false) (operations R Y false))
    (b : ∀ (_ : d = true), Unary.Taylor.Input T.oddFrame R.oddFrame q.arrow.terms
      (operations T N true) (operations R Y true)) :
    ∃ L, Linked T R N Y M L ∧
      (d = true → ∃ P, Signed T R N Y M P ∧ downstairs P = L) := by
  cases d
  · exact ⟨_,even_comparison T R N Y (a rfl) q.strict large sq,by simp⟩
  · have s : Signed T R N Y M (b rfl).odd.toStrict :=
      signed_comparison T R N Y (b rfl) q.strict (dr rfl) large sq
    exact ⟨_,s.link,fun _ => ⟨_,s,rfl⟩⟩

#print axioms Signed.link
#print axioms linked_route
end LinearRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
