import HigherReconstruction.PeifferNodeCompletedOriginalMarkedMatrices31
import HigherReconstruction.PeifferNodeCompletedLocalMarkScalarRelations31

/-! Evaluate the existing original marked matrices on the three
kernel-generator coordinate vectors in both completed charts. On
these two charts themselves, use the actual four scalar relations. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open TensorProduct
universe u

inductive LiteralNodeKernelGenerator31
  | one | a | b

def literalNodeMarkedMatrixApply31 {K : Type*} [Semiring K]
    (m : Matrix (Fin 2) (Fin 2) K) (v : K × K) : K × K :=
  (m 0 0 * v.1 + m 0 1 * v.2, m 1 0 * v.1 + m 1 1 * v.2)

def literalNodeMarkedMatrixProbeVector31 {K : Type*} [Semiring K] (a b : K) :
    LiteralNodeKernelGenerator31 → K × K
  | .one => (1,0)
  | .a => (0,a)
  | .b => (0,b)

def literalNodeMarkedMatrixProbeOutput31 {K : Type*} [Ring K] (u w v a b : K) :
    LiteralNodeOriginalMark31 → LiteralNodeKernelGenerator31 → K × K
  | .e, .one => (1,0)
  | .e, .a => (0,0)
  | .e, .b => (0,0)
  | .z, .one => (1,0)
  | .z, .a => (0,-a)
  | .z, .b => (0,-b)
  | .a, .one => (0,a)
  | .a, .a => (u,0)
  | .a, .b => (w,0)
  | .b, .one => (0,b)
  | .b, .a => (w,0)
  | .b, .b => (v,0)

/-- Entry notation definitionally equal to the literal matrix
notation in the already checked four original matrices. -/
private def nodeMarkedProbeEntries31 {K : Type*} (u v w z : K) :
    Matrix (Fin 2) (Fin 2) K :=
  fun i j => if i=0 then (if j=0 then u else v) else (if j=0 then w else z)

private theorem nodeMarkedMatrixProbes31 {K : Type*} [Ring K]
    (m : LiteralNodeOriginalMark31 → Matrix (Fin 2) (Fin 2) K)
    (u w v a b aTop bTop : K)
    (he : m .e = nodeMarkedProbeEntries31 1 0 0 0)
    (hz : m .z = nodeMarkedProbeEntries31 1 0 0 (-1))
    (ha : m .a = nodeMarkedProbeEntries31 0 aTop a 0)
    (hb : m .b = nodeMarkedProbeEntries31 0 bTop b 0)
    (haa : aTop * a = u) (hab : aTop * b = w)
    (hba : bTop * a = w) (hbb : bTop * b = v)
    (mark : LiteralNodeOriginalMark31) (gen : LiteralNodeKernelGenerator31) :
    literalNodeMarkedMatrixApply31 (m mark) (literalNodeMarkedMatrixProbeVector31 a b gen) =
      literalNodeMarkedMatrixProbeOutput31 u w v a b mark gen := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  cases mark <;> cases gen <;> simp_all [literalNodeMarkedMatrixApply31,
    literalNodeMarkedMatrixProbeVector31, literalNodeMarkedMatrixProbeOutput31, nodeMarkedProbeEntries31]

section ActualTensor
variable (D A F : Type*) [CommRing D] [CommRing A] [CommRing F] [Algebra D A] [Algebra D F]

private theorem tensorNodeMarkedUProbes31
    (m : LiteralNodeOriginalMark31 → Matrix (Fin 2) (Fin 2) (F ⊗[D] A))
    (u w v : F) (t : F ⊗[D] A)
    (he : m .e = nodeMarkedProbeEntries31 1 0 0 0)
    (hz : m .z = nodeMarkedProbeEntries31 1 0 0 (-1))
    (ha : m .a = nodeMarkedProbeEntries31 0 (u ⊗ₜ[D] (1 : A)) 1 0)
    (hb : m .b = nodeMarkedProbeEntries31 0 (w ⊗ₜ[D] (1 : A)) t 0)
    (hut : (u ⊗ₜ[D] (1 : A)) * t = (w ⊗ₜ[D] (1 : A)))
    (hwt : (w ⊗ₜ[D] (1 : A)) * t = (v ⊗ₜ[D] (1 : A))) :
    ∀ mark gen,
      literalNodeMarkedMatrixApply31 (m mark) (literalNodeMarkedMatrixProbeVector31 1 t gen) =
        literalNodeMarkedMatrixProbeOutput31 (u ⊗ₜ[D] (1 : A)) (w ⊗ₜ[D] (1 : A))
          (v ⊗ₜ[D] (1 : A)) 1 t mark gen :=
  nodeMarkedMatrixProbes31 m _ _ _ 1 t _ _ he hz ha hb (mul_one _) hut (mul_one _) hwt

private theorem tensorNodeMarkedWProbes31
    (m : LiteralNodeOriginalMark31 → Matrix (Fin 2) (Fin 2) (F ⊗[D] A))
    (u w v : F) (j : F ⊗[D] A)
    (he : m .e = nodeMarkedProbeEntries31 1 0 0 0)
    (hz : m .z = nodeMarkedProbeEntries31 1 0 0 (-1))
    (ha : m .a = nodeMarkedProbeEntries31 0 (w ⊗ₜ[D] (1 : A)) j 0)
    (hb : m .b = nodeMarkedProbeEntries31 0 (v ⊗ₜ[D] (1 : A)) 1 0)
    (hwj : (w ⊗ₜ[D] (1 : A)) * j = (u ⊗ₜ[D] (1 : A)))
    (hvj : (v ⊗ₜ[D] (1 : A)) * j = (w ⊗ₜ[D] (1 : A))) :
    ∀ mark gen,
      literalNodeMarkedMatrixApply31 (m mark) (literalNodeMarkedMatrixProbeVector31 j 1 gen) =
        literalNodeMarkedMatrixProbeOutput31 (u ⊗ₜ[D] (1 : A)) (w ⊗ₜ[D] (1 : A))
          (v ⊗ₜ[D] (1 : A)) j 1 mark gen :=
  nodeMarkedMatrixProbes31 m _ _ _ j 1 _ _ he hz ha hb hwj (mul_one _) hvj (mul_one _)
end ActualTensor

variable (k : Type u) [Field k]

def literalNodeCompletedMarkedMatrixUProbes31 :=
  @tensorNodeMarkedUProbes31 ↥(cone k) ↥(chartU k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartU k)))
    (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeUAlgebra31 k) (literalNodeOriginalCompletionAlgebra31 k)
    (literalNodeCompletedMarkU31 k) (reflection k).u (reflection k).w (reflection k).v
    (literalCompletedNodeT31 k) rfl rfl rfl rfl
    (literalNodeCompletedLocalMarkUT31 k) (literalNodeCompletedLocalMarkWT31 k)

def literalNodeCompletedMarkedMatrixWProbes31 :=
  @tensorNodeMarkedWProbes31 ↥(cone k) ↥(chartW k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartW k)))
    (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeWAlgebra31 k) (literalNodeOriginalCompletionAlgebra31 k)
    (literalNodeCompletedMarkW31 k) (reflection k).u (reflection k).w (reflection k).v
    (literalCompletedNodeJ31 k) rfl rfl rfl rfl
    (literalNodeCompletedLocalMarkWJ31 k) (literalNodeCompletedLocalMarkVJ31 k)

#print axioms literalNodeCompletedMarkedMatrixUProbes31
#print axioms literalNodeCompletedMarkedMatrixWProbes31
end HigherReconstruction.ResidueDual.Node.Cech
end
