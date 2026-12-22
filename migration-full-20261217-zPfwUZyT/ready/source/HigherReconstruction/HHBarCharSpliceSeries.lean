import HigherReconstruction.HHBarCharSpliceRead
import HigherReconstruction.HHBarCharSpliceSystem

/-! Each fixed path involves finitely many polynomial vertices.
The degree bound may grow with the path, not with a chosen truncation
of the Hochschild cochain. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Splice
open Prism K.Polys
variable {D : RawDG k g} {W : Prism.Odd D} {E : StrictUnit D}
variable [Infinite k] {r : ℕ}
set_option maxHeartbeats 900000

variable (J : ∀ t : k, Gauge.Lift W E t) (z : D.bar.cycles p)
  (hJ : Poly (fun t => (J t).v))

omit [Infinite k] in
theorem poly_jet (E : StrictUnit D) (H : Op k A) (n : ℕ) :
    Poly (fun t => Gauge.Valid.jet E H t n) := by
  have s (r : ℕ) : Poly (fun t => Gauge.Valid.scaled E H t r) := by
    have h := poly_pow (Poly.const (k:=k)
      (((-1:k)^r / (r.factorial:k)) • Gauge.Valid.term E H r)) r
    convert h using 1
    funext t
    rw [Gauge.Valid.scaled,smul_smul,←mul_div_assoc,←mul_pow,mul_neg_one]
  induction n with
  | zero =>
    simp only [Gauge.Valid.jet,zero_add,Finset.sum_range_one]
    exact s 0
  | succ n ih =>
    simp only [Gauge.Valid.jet,Finset.sum_range_succ _ (n+1)]
    exact ih.add (s _)

include hJ
omit [Infinite k] in
theorem poly_node (i : Bool) : Poly (fun t => node (J t) i) := by
  cases i
  · exact Poly.const _
  · exact hJ

omit [Infinite k] in
theorem poly_line (i : Bool) (js : List Bool) (v : V k A) :
    Poly (fun t => line (J t) i js v) := by
  induction js generalizing i v with
  | nil =>
    simp only [line_empty]
    exact poly_map ((counit k A v) • LinearMap.id) (poly_node J hJ i)
  | cons j s ih =>
    induction v using by_first with
    | zero => simp only [map_zero]; exact Poly.zero
    | add u v h q => simp only [map_add]; exact h.add q
    | smul c u h => simp only [map_smul]; exact poly_map (c • LinearMap.id) h
    | empty => simp only [line,first_one]; exact Poly.zero
    | cons a u =>
      simp only [line_cons]
      exact poly_pair ((mix D).flip a) (poly_node J hJ i) (ih j u)

def assemble (hJ : Poly (fun t => (J t).v)) : System W p where
  f t := readout (J t) z
  poly i s v := poly_map (coeval z) (poly_line J hJ i s v)
  grade t i s _ _ h := readout_grade (J t) z i s h
  scalar t i w := scalar_cocycle (J t) z i w

#print axioms poly_jet
#print axioms poly_line
#print axioms assemble
end Splice
end HigherReconstruction.Characteristic.DiagonalBar
