import HigherReconstruction.GBEncode
import HigherReconstruction.GBProducts

/-!
# The candidate normal words are stable under each surviving vertex and arrow
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted
open Edge
universe u
variable {K B : Type u} [Field K] [Ring B] [Algebra K B]
set_option maxHeartbeats 1800000



variable (L : Arms B)

theorem vertex_left (i : V) (x : Rows K) :
    L.E i * encode L x = encode L (mask i x) := by
  fin_cases i <;> simp [expand,mul_add,L.ortho,
    L.start L.sU,L.start L.sV,L.start L.sP,L.start L.sQ,L.start L.returnSrc,L.start L.plusSrc,L.start L.minusSrc,
    mask_apply,rowSrc]

theorem arrow_U (x : Rows K) :
    L.U * encode L x = encode L (actU x) := by
  simp [expand,mul_add,L.stop L.tU,
    L.vanish L.tU L.sU (by decide),
    L.vanish L.tU L.sP (by decide),
    L.vanish L.tU L.sQ (by decide),
    L.vanish L.tU L.returnSrc (by decide),
    L.vanish L.tU L.minusSrc (by decide),
    L.strand₁,actU]

theorem arrow_V (x : Rows K) :
    L.V' * encode L x = encode L (actV' x) := by
  simp [expand,mul_add,L.stop L.tV,
    L.vanish L.tV L.sV (by decide),
    L.vanish L.tV L.sQ (by decide),
    L.vanish L.tV L.plusSrc (by decide),
    L.vanish L.tV L.minusSrc (by decide),
    L.left,L.strand₄,actV']

theorem arrow_P (x : Rows K) :
    L.P * encode L x = encode L (actP x) := by
  simp [expand,mul_add,L.stop L.tP,
    L.vanish L.tP L.sU (by decide),
    L.vanish L.tP L.sV (by decide),
    L.vanish L.tP L.sP (by decide),
    L.vanish L.tP L.returnSrc (by decide),
    L.vanish L.tP L.plusSrc (by decide),
    L.viaMinus,L.strand₂,actP]

theorem arrow_Q (x : Rows K) :
    L.Q' * encode L x = encode L (actQ' x) := by
  simp [expand,mul_add,L.stop L.tQ,
    L.vanish L.tQ L.sV (by decide),
    L.vanish L.tQ L.sQ (by decide),
    L.vanish L.tQ L.plusSrc (by decide),
    L.vanish L.tQ L.minusSrc (by decide),
    L.right,L.strand₃,actQ']

#print axioms vertex_left
#print axioms arrow_P
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted

