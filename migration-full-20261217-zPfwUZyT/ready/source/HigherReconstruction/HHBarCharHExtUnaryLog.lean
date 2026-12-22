import HigherReconstruction.HHBarCharHExtUnaryBar
import HigherReconstruction.ContactBarExponential

/-!
# Optional §3.1 join: the actual unmarked minimal map has a logarithm
The exterior normalization and the full finite-on-words logarithm are
separate verified inputs. Neither the existence of a minimal comparison
nor the graph-formula equivariance is inferred from these statements.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Unary.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.ContactFormal.BarLog
open scoped TensorProduct
open Finset

variable {k B I J : Type*} [Field k] [CharZero k]

/-- Finite-on-words logarithm, actual coderivation equation and recovery
of the Taylor intertwiner on the two bar differentials. -/
def Logarithmic (f : List B → Letters k B) (d d' : Module.End k (Words k B)) : Prop :=
  let N := expand f - 1
  ∃ nil : LocallyNilpotent N,
    let L := logarithm N nil
    LocallyNilpotent L ∧
      (∀ x, deconcat (L x) = TensorProduct.map L 1 (deconcat x) + TensorProduct.map 1 L (deconcat x)) ∧
      (∀ x q, (∀ i, q < i → (N^i) x = 0) →
        (∑ i ∈ range (q+1), (i.factorial:k)⁻¹ • (L^i) x) = expand f x) ∧
      (∀ x q r, (∀ i, q < i → (N^i) (d x) = 0) → (∀ i, r < i → (N^i) x = 0) →
        (∑ i ∈ range (q+1), (i.factorial:k)⁻¹ • (L^i) (d x)) =
          d' (∑ i ∈ range (r+1), (i.factorial:k)⁻¹ • (L^i) x))

namespace Input

section
variable {X Y : Type*} [Ring X] [Ring Y] [Module k X] [Module k Y]
    [IsScalarTower k X X] [SMulCommClass k X X]
    [IsScalarTower k Y Y] [SMulCommClass k Y Y]
    {P : Layers k X} {Q : Layers k Y} {D : Weights P} {E : Weights Q}
    {T : Frame D} {S : Frame E} {c : List T.B → Letters k S.B}
    {s : List T.B → Letters k T.B} {t : List S.B → Letters k S.B}
    (a : Input T S c s t) (N : Normal D E a.f₁)

theorem positive : UnaryPositive T.e (T.encode N.unary) := N.positive T

theorem gauge (l : ℕ) (he : ∀ i, T.e i ≤ l) :
    Logarithmic (adjusted T S c N.toStrict) (insertionBar T.g s)
      (insertionBar T.g (transfer (linear T S N.toStrict) t)) := by
  let f := adjusted T S c N.toStrict
  let u := T.encode N.unary
  let d := insertionBar T.g s
  let d' := insertionBar T.g (transfer (linear T S N.toStrict) t)
  have hu : ∀ i, f [i] = u (Finsupp.single i 1) := a.singleton N
  have hp : UnaryPositive T.e u := a.positive N
  exact ⟨triangular_locally_nilpotent (expand f - 1) T.e l he (taylor_triangular T.e f u hu hp),
    normalized_taylor_gauge f u T.e l hu hp he d d' (a.normalized_chain N)⟩
end

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem even_gauge {T : Frame (evenWeights k I)} {S : Frame (evenWeights k J)}
    {c : List T.B → Letters k S.B} {s : List T.B → Letters k T.B} {t : List S.B → Letters k S.B}
    (a : Input T S c s t) :
    Logarithmic (adjusted T S c a.even.toStrict) (insertionBar T.g s)
      (insertionBar T.g (transfer (linear T S a.even.toStrict) t)) :=
  a.gauge a.even (Fintype.card I) (even_bound T)

theorem odd_gauge {T : Frame (oddWeights k I)} {S : Frame (oddWeights k J)}
    {c : List T.B → Letters k S.B} {s : List T.B → Letters k T.B} {t : List S.B → Letters k S.B}
    (a : Input T S c s t) :
    Logarithmic (adjusted T S c a.odd.toStrict) (insertionBar T.g s)
      (insertionBar T.g (transfer (linear T S a.odd.toStrict) t)) :=
  a.gauge a.odd (Fintype.card I) (odd_bound T)

#print axioms positive
#print axioms gauge
#print axioms even_gauge
#print axioms odd_gauge
end Input
end HigherReconstruction.Characteristic.K.HExt.Unary.Taylor

