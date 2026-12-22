import HigherReconstruction.QDFactor

/-! Homogeneous projection on the very same completed h-product.
The two summands of its native Faces.d raise the cohomological label
by one, including the adjoining h face. -/
noncomputable section
namespace HigherReconstruction.PCDual.Pieces
open CompletedFiltration PCTensor
universe u
variable {k : Type u} [Field k]

def nativeDegreePart (P : Pieces k) (n : ℤ) : Module.End k P.Total :=
  LinearMap.pi (fun j => (transpose ((P.word j).data.proj n)).comp (LinearMap.proj j))

theorem nativeDegreePart_mem (P : Pieces k) (n : ℤ) (x : P.Total) :
    P.nativeDegreePart n x ∈ P.grade n := by
  intro j
  exact (P.word j).data.restrict_mem n (x j)

theorem nativeDegreePart_of_mem (P : Pieces k) (n : ℤ) (x : P.Total)
    (hx : x ∈ P.grade n) : P.nativeDegreePart n x = x := by
  funext j
  apply LinearMap.ext
  intro z
  change x j ((P.word j).data.proj n z) = x j z
  exact ((P.word j).data.pc_mem.mp (hx j) z).symm

namespace Cuts
variable {P : Pieces k} (a : Cuts P)

theorem nativeDegreePart_d (n : ℤ) (x : P.Total) :
    a.faces.d (P.nativeDegreePart n x) = P.nativeDegreePart (n+1) (a.faces.d x) := by
  funext j
  apply LinearMap.ext
  intro z
  change x j ((P.word j).data.proj n ((P.word j).data.d z)) +
      x (j+1) ((P.word (j+1)).data.proj n ((a.next j).e z)) =
    x j ((P.word j).data.d ((P.word j).data.proj (n+1) z)) +
      x (j+1) ((a.next j).e ((P.word j).data.proj (n+1) z))
  have h := (a.next j).proj_comm (n+1) z
  rw [show n+1-1 = n by omega] at h
  rw [(P.word j).data.proj_d n z, h]

#print axioms nativeDegreePart_d
end Cuts
#print axioms nativeDegreePart_mem
#print axioms nativeDegreePart_of_mem
end HigherReconstruction.PCDual.Pieces
end
