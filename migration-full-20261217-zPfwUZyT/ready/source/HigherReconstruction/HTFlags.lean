import HigherReconstruction.HSOpen

/-!
# Upper bounds on all local flag lengths, not only local embedding dimensions
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Local
open IsLocalRing Singular V Section Height
open MvPowerSeries (X C)
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)
local notation "𝕋" => (X t : S K)
local notation "𝕏" => (X x : S K)
set_option maxRecDepth 4800
set_option maxHeartbeats 1500000



open ResidueDual.Node.Sing

theorem short_flag {p : Ideal (S K)} (hp : p.IsPrime) {d : ℕ} (flag : Flag (equation c) p d)
    (small : p < maximalIdeal (S K)) : d < 3 := by
  letI := ambient_noetherian K
  letI : IsDomain (S K) := NoZeroDivisors.to_isDomain _
  exact lt_of_not_ge fun hd => Prime.upper (disk_system K) p small (H_nonzero c)
    (Flags.of_three flag hd)

theorem flag_bound {p : Ideal (S K)} {d : ℕ} (flag : Flag (equation c) p d) : d < 4 := by
  by_contra! hd
  obtain ⟨q,h,m⟩ := flag
  let i : Fin (d+1) := ⟨0,by omega⟩
  let j : Fin (d+1) := ⟨1,by omega⟩
  let k : Fin (d+1) := ⟨2,by omega⟩
  let l : Fin (d+1) := ⟨3,by omega⟩
  let a : Fin (d+1) := ⟨4,by omega⟩
  have small := (h (show l < a from Nat.lt_succ_self _)).trans_le
    (le_maximalIdeal (m a).1.ne_top)
  have more : Three (equation c) (q l) :=
    ⟨_,(m k).1,h (show k < l from Nat.lt_succ_self _),_,(m j).1,
     h (show j < k from Nat.lt_succ_self _),_,(m i).1,(m i).2.1,h (show i < j from Nat.lt_succ_self _)⟩
  letI := ambient_noetherian K
  letI : IsDomain (S K) := NoZeroDivisors.to_isDomain _
  letI := (m l).1
  exact Prime.upper (disk_system K) (q l) small (H_nonzero c) more

#print axioms short_flag
#print axioms flag_bound

end HigherReconstruction.D5Contact.Formal.Geometry.Local

