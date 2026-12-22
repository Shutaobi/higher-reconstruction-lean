import HigherReconstruction.PeifferLiteralNativeTaylorBKSWord31
import HigherReconstruction.PeifferLiteralNativeTaylorGammaBalancedAll31
import HigherReconstruction.PeifferMarkedFullQuotientUnary31

/-! Compare the actual native BKS read with the raw balanced word
projection on the same ordinary full quotient. -/

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open PeifferLinear PeifferBridge TwoTerm FiniteQuotient FiniteQuotient.Standard
open IsLocalRing ResidueDual ResidueDual.Series
universe u
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [IsAdicComplete (maximalIdeal R) R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {A : Order k R M} [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M] {G : A.Model}

local notation "W₁" => Corner.data (C R M) k
local notation "A₁" => Corner.A (C R M) k

def literalFullNativeBKSCycle31 (i : A.Unmarked G) (x y z : A₁) :
    letI := A.active
    MarkedFullCycle31 W₁ (-1) := by
  letI := A.active
  let W := W₁
  let r : W.Q := actualNativeBKSTernary31 i x y z
  have h : r ∈ W.piece 1 ⊓ LinearMap.ker W.d :=
    actualNativeBKSTernary_closed31 i x y z
  refine ⟨r, ⟨?_, h.2⟩⟩
  change r ∈ W.signedPiece (-1)
  rw [W.signed_nonpos (by decide : (-1 : ℤ) ≤ 0)]
  exact h.1

theorem literalFullNativeBKSCycle_project31 (i : A.Unmarked G) (x y z : A₁) :
    letI := A.active
    let W := W₁
    let t := actualPeifferTaylorChoice i
    W.words.fragment.π (W.out1 (literalFullNativeBKSCycle31 i x y z).val) =
      -HigherReconstruction.gamma (balanced W).act t.σ (fun a b => t.v a b) x y z := by
  letI := A.active
  let W := W₁
  let t := actualPeifferTaylorChoice i
  let r : W.Q := actualNativeRawTernary i x y z
  have h : r ∈ W.piece 1 ⊓ LinearMap.ker W.d := actualNativeRawTernary_closed i x y z
  let u : W.piece 1 := ⟨r, h.1⟩
  have hu : W.d u.val = 0 := h.2
  have h0 : W.words.fragment.π (W.out1 r) = actualBalancedRead W r :=
    (actualVacuumCycle_exact W u hu).2.1
  have h1 : actualBalancedRead W r = ((balanced W).bar2 t t.v) x y z :=
    actualNativeRawTernary_balanced31 i x y z
  have h2 : ((balanced W).bar2 t t.v) x y z =
      HigherReconstruction.gamma (balanced W).act t.σ (fun a b => t.v a b) x y z :=
    (balanced W).bar2_apply t t.v x y z
  have hs : actualNativeBKSTernary31 i x y z = -r :=
    actualNativeBKSTernary_eq_neg31 i x y z
  change W.words.fragment.π (W.out1 (actualNativeBKSTernary31 i x y z)) =
    -HigherReconstruction.gamma (balanced W).act t.σ (fun a b => t.v a b) x y z
  rw [hs, map_neg, map_neg]
  exact congrArg (fun v : W.words.fragment.D => -v) (h0.trans (h1.trans h2))

#print axioms literalFullNativeBKSCycle_project31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
