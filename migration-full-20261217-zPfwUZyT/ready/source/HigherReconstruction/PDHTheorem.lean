import HigherReconstruction.PDAction
import HigherReconstruction.PDAdjoin

/-!
# §6.2 (lem:completed-h-invariance) in weak dual coordinates

Source and target multiplications are *continuous morphisms* out of
the completed tensor. The input is not a chosen Künneth comparison or
a chosen filtration. It consists of exactly the grading/test coordinates,
continuous chain multiplication, associativity, and a closed idempotent,
with a continuous dg algebra map preserving the idempotent. No unit or
bound on the dimension of the graded components is required.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

variable {X Y T : Type u}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup T] [Module k T]
variable {A : Discrete k V} {B : Discrete k W} {C : Discrete k Z}

variable {D : Discrete k X} {E : Discrete k Y} {L : Discrete k T}

def predual (s : Chain B.pc A.pc)
    (hc : @Continuous _ _ (weak k W) (weak k V) s.f) : Arrow A B :=
  Classical.choose (discrete_of_continuous s hc)

theorem predual_pc (s : Chain B.pc A.pc)
    (hc : @Continuous _ _ (weak k W) (weak k V) s.f) :
    (predual s hc).pc = s := Classical.choose_spec (discrete_of_continuous s hc)

theorem predual_unique {s t : Arrow A B} (h : s.pc = t.pc) : s = t := by
  have hu : s.f = t.f := by
    ext x;apply separated (k:=k); intro l
    exact congrArg (fun q : Chain B.pc A.pc => q.f l x) h
  cases s; cases t; simp only at hu; cases hu; rfl

structure AlgebraData (A : Discrete k V) where
  μ : Chain (A.tensor A).pc A.pc
  continuous : @Continuous _ _ (weak k (V ⊗[k] V)) (weak k V) μ.f
  assoc : ∀ x y z, μ.f (pairing (μ.f (pairing x y)) z) =
    μ.f (pairing x (μ.f (pairing y z)))
  e : Dual k V
  grade : e∈A.pc.C 0
  closed : A.pc.d e = 0
  idem : μ.f (pairing e e) = e

namespace AlgebraData
variable (D : AlgebraData A) (E : AlgebraData B)

def pointed : Pointed A where
  p := predual D.μ D.continuous
  a := ⟨D.e,D.grade,D.closed⟩
  assoc := by
    intro x y z
    simp only [Arrow.mulTest,predual_pc]
    exact D.assoc x y z
  idem := by
    rw [Arrow.mulTest,predual_pc]
    exact D.idem

theorem mul_eq (x y : Dual k V) : D.pointed.mul x y = D.μ.f (pairing x y) := by
  change (predual D.μ D.continuous).pc.f (pairing x y) = _
  rw [predual_pc]

def first := D.pointed.corners.pieces
abbrev bar := D.pointed.bar

structure Hom : Type u where
  f : Chain B.pc A.pc
  cont : @Continuous _ _ (weak k W) (weak k V) f.f
  vertex : f.f E.e = D.e
  mult : ∀ x y, f.f (E.μ.f (pairing x y)) = D.μ.f (pairing (f.f x) (f.f y))

namespace Hom
variable {D E} (t : Hom D E)

def arrow := predual t.f t.cont

theorem arrow_pc : t.arrow.pc = t.f := predual_pc t.f t.cont

theorem multiplicative : D.pointed.Hom E.pointed t.arrow := by
  constructor
  · intro x y
    rw [t.arrow_pc,D.mul_eq,E.mul_eq,t.mult]
  · rw [t.arrow_pc];exact t.vertex.symm

def induced : Chain E.bar D.bar :=
  D.pointed.barMap E.pointed t.arrow t.multiplicative

theorem weight_zero (x : E.first.Total) : t.induced.f x 0 = t.f.f (x 0) := by
  change t.arrow.pc.f (x 0) = _
  rw [t.arrow_pc]

theorem finite_words {n : ℤ} {x : E.first.Total} (hx : x∈E.bar.C n) :
    ∀ q, (-n).toNat < q → x q = 0 := E.pointed.stop n x hx

theorem completed_h_invariance (hq : QuasiIso t.f) : QuasiIso t.induced := by
  apply D.pointed.h_quasi E.pointed t.arrow t.multiplicative
  rwa [t.arrow_pc]

#print axioms completed_h_invariance
#print axioms weight_zero
#print axioms finite_words
end Hom
end AlgebraData
end HigherReconstruction.PCDual

