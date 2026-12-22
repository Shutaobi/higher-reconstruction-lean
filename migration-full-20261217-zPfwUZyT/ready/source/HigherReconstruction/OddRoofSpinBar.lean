import HigherReconstruction.OddRoofSpinSite
import HigherReconstruction.OddRoofSpinLists
import HigherReconstruction.OddRoofSpinEmbed
import HigherReconstruction.OddRoofMC
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}

namespace Sym
open Equiv
variable {n : ℕ} {i j u₀ v₀ : Fin n} {π : Equiv.Perm (Fin n)}
  {d : Fin n → ℤ} {X : Fin n → Key I} {R : Table P}


namespace Power
variable {A V : Type} [AddCommGroup V] [Module k V]

namespace Slice
variable {a b : ℕ}

namespace Bar
variable [CharZero k]

def binaryOnly (hw : 1 < W) (k : Type) [Field k] [CharZero k] (o : Weight.Labels I) :
    List (Key I) → Letters k (Key I)
  | [i,j] => (2:k)⁻¹ • pairKeys hw k o i j
  | _ => 0

theorem graded (hw : 1 < W) (k : Type) [Field k] [CharZero k] (o : Weight.Labels I) :
    ArrayGraded grade 1 (binaryOnly hw k o) := by
  intro w t ht
  match w with
  | [] | [_] | _::_::_::_ => simp only [binaryOnly,Finsupp.support_zero,notMem_empty] at ht
  | [i,j] =>
    rw [binaryOnly] at ht
    have hz := Finsupp.mem_support_iff.mp (Finsupp.support_smul ht)
    rw [pairKeys_entry] at hz
    have e : deg t = deg i + deg j := by
      by_contra he
      exact hz (pair_slice (W:=W) o k i j t (fun h => he h.1))
    simp only [grade,degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega

def D (hw : 1 < W) (k : Type) [Field k] [CharZero k] (o : Weight.Labels I) :
    Characteristic.Op k (Key I) := insertionBar grade (binaryOnly hw k o)

theorem D_pack (hw : 1 < W) (k : Type) [Field k] [CharZero k] (o : Weight.Labels I) :
    D hw k o = pack grade 1 (binaryOnly hw k o) := by
  exact (pack_uncurved grade (m:=binaryOnly hw k o) rfl).symm

theorem D_read (hw : 1 < W) (k : Type) [Field k] [CharZero k] (o : Weight.Labels I) :
    Characteristic.read (D hw k o) = binaryOnly hw k o := by
  rw [D_pack,pack_read]

theorem D_form (hw : 1 < W) (k : Type) [Field k] [CharZero k] (o : Weight.Labels I) :
    Form grade 1 (D hw k o) := by
  rw [D_pack]
  exact pack_form (graded hw k o)

theorem other (hw : 1 < W) (k : Type) [Field k] [CharZero k] (o : Weight.Labels I)
    (p : ThreePieces (Key I)) (h : p.2.1.length ≠ 2) :
    BarVariation.insertAt grade (binaryOnly hw k o) p = 0 := by
  have hz : binaryOnly hw k o p.2.1 = 0 := by
    rw [binaryOnly]
    intro i j e
    exact h (e ▸ rfl)
  rw [BarVariation.insertAt,hz,map_zero,mul_zero,zero_mul,smul_zero]

theorem seam (hw : 1 < W) (k : Type) [Field k] [CharZero k] (o : Weight.Labels I)
    (j : Fin (1+b)) (X : Fin (2+b) → Key I) :
    embed k (Key I) (1+b) (atSeam hw k o j (basisWord k X)) =
      BarVariation.insertAt grade (binaryOnly hw k o) (site X j) := by
  rw [atSeam_formula,map_smul,map_smul,BarVariation.insertAt]
  dsimp only [contraction,site]
  rw [lead_take,binaryOnly,pairKeys_eq,map_smul,mul_smul_comm,smul_mul_assoc]
  rw [smul_comm ((2:k)⁻¹)]
  simp only [map_sum,map_smul,embed_word,replaced,word_append,letter_single,
    one_smul,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
  rfl

#print axioms graded
#print axioms D_pack
#print axioms D_read
#print axioms D_form
#print axioms other
#print axioms seam
end Bar
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
