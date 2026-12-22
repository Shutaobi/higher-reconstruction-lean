import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarCleanEquiv21
import HigherReconstruction.PeifferCountUnary

/-! Integer weight support of the same normalized quotient through
its marked clean-block coordinates. This is a true homogeneous
submodule in the finite-support word algebra, not a parity test. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular
variable {k : Type} [Field k] {J : ℤ → Type}

def normalizedCobCleanWordCoordinates21 (k : Type) [Field k] (u : Sigma J) :
    NormalizedBlockAlgebra21 k u ≃ₐ[k] Words k (CleanBlock21 u) :=
  (normalizedBlockCleanEquiv21 k u).trans FreeAlgebra.equivMonoidAlgebraFreeMonoid

theorem normalizedCobCleanWordCoordinates_block21 (u : Sigma J) (b : CleanBlock21 u) :
    normalizedCobCleanWordCoordinates21 k u (normalizedBlock21 (k:=k) u b.val) = word [b] := by
  let F : CleanBlock21 u → Words k (CleanBlock21 u) :=
    fun c => MonoidAlgebra.of k (FreeMonoid (CleanBlock21 u)) (FreeMonoid.of c)
  change FreeAlgebra.lift k F (normalizedBlockCleanEquiv21 k u (normalizedBlock21 (k:=k) u b.val)) =
    word [b]
  rw [normalizedBlockCleanEquiv_onBlock21,normalizedBlockCleanValue_clean21]
  exact (FreeAlgebra.lift_ι_apply (R:=k) F b).trans rfl

def normalizedCobCleanWord21 (k : Type) [Field k] (u : Sigma J)
    (bs : List (CleanBlock21 u)) : NormalizedBlockAlgebra21 k u :=
  (bs.map fun b => normalizedBlock21 (k:=k) u b.val).prod

theorem normalizedCobCleanWordCoordinates_word21 (u : Sigma J) (bs : List (CleanBlock21 u)) :
    normalizedCobCleanWordCoordinates21 k u (normalizedCobCleanWord21 k u bs) = word bs := by
  induction bs with
  | nil =>
    change normalizedCobCleanWordCoordinates21 k u 1 = word []
    rw [map_one,word_nil]
  | cons b bs ih =>
    change normalizedCobCleanWordCoordinates21 k u
      (normalizedBlock21 (k:=k) u b.val * normalizedCobCleanWord21 k u bs) = word (b::bs)
    have h : word (k:=k) (b::bs) = word [b] * word bs := word_append [b] bs
    rw [map_mul,normalizedCobCleanWordCoordinates_block21,ih,← h]

def normalizedCobCleanBlockDegree21 {u : Sigma J} (b : CleanBlock21 u) : ℤ :=
  degree (susp J) b.val.val + 1

def normalizedCobCleanDegree21 (u : Sigma J) (w : FreeMonoid (CleanBlock21 u)) : ℤ :=
  degree normalizedCobCleanBlockDegree21 (FreeMonoid.toList w)

def normalizedCobIntegralPiece21 (k : Type) [Field k] (u : Sigma J) (n : ℤ) :
    Submodule k (NormalizedBlockAlgebra21 k u) :=
  (BarTriangular.Homogeneous k (normalizedCobCleanBlockDegree21 (u:=u)) n).comap
    (normalizedCobCleanWordCoordinates21 k u).toLinearMap

theorem mem_normalizedCobIntegralPiece21 (u : Sigma J) (n : ℤ) (x : NormalizedBlockAlgebra21 k u) :
    x ∈ normalizedCobIntegralPiece21 k u n ↔
      ∀ w ∈ (normalizedCobCleanWordCoordinates21 k u x).support, normalizedCobCleanDegree21 u w = n :=
  Finsupp.mem_supported k _

theorem normalizedCobIntegralPiece_word21 (u : Sigma J) (bs : List (CleanBlock21 u)) :
    normalizedCobCleanWord21 k u bs ∈ normalizedCobIntegralPiece21 k u
      (degree normalizedCobCleanBlockDegree21 bs) := by
  change normalizedCobCleanWordCoordinates21 k u (normalizedCobCleanWord21 k u bs) ∈
    BarTriangular.Homogeneous k normalizedCobCleanBlockDegree21 (degree normalizedCobCleanBlockDegree21 bs)
  rw [normalizedCobCleanWordCoordinates_word21]
  exact word_grade normalizedCobCleanBlockDegree21 bs

theorem normalizedCobIntegralPiece_one21 (u : Sigma J) :
    (1 : NormalizedBlockAlgebra21 k u) ∈ normalizedCobIntegralPiece21 k u 0 := by
  change normalizedCobCleanWordCoordinates21 k u 1 ∈
    BarTriangular.Homogeneous k (normalizedCobCleanBlockDegree21 (u:=u)) 0
  rw [map_one,← word_nil]
  exact word_grade normalizedCobCleanBlockDegree21 []

theorem normalizedCobIntegralPiece_mul21 (u : Sigma J) {i j : ℤ} {x y : NormalizedBlockAlgebra21 k u}
    (hx : x ∈ normalizedCobIntegralPiece21 k u i) (hy : y ∈ normalizedCobIntegralPiece21 k u j) :
    x*y ∈ normalizedCobIntegralPiece21 k u (i+j) := by
  change normalizedCobCleanWordCoordinates21 k u x ∈
    BarTriangular.Homogeneous k normalizedCobCleanBlockDegree21 i at hx
  change normalizedCobCleanWordCoordinates21 k u y ∈
    BarTriangular.Homogeneous k normalizedCobCleanBlockDegree21 j at hy
  change normalizedCobCleanWordCoordinates21 k u (x*y) ∈
    BarTriangular.Homogeneous k normalizedCobCleanBlockDegree21 (i+j)
  rw [map_mul]
  exact grade_mul hx hy

#print axioms normalizedCobCleanWordCoordinates_block21
#print axioms normalizedCobCleanWordCoordinates_word21
#print axioms mem_normalizedCobIntegralPiece21
#print axioms normalizedCobIntegralPiece_word21
#print axioms normalizedCobIntegralPiece_one21
#print axioms normalizedCobIntegralPiece_mul21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
