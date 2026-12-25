import HigherReconstruction.PaperJoins.Sec085NativeSYStalkConeTargetFixed

/- The actual stalk SES in the canonical singular-Yoneda model, with BOTH
specified module maps. The quotient stalk is reached via the real
quasi-isomorphism of the literal cone; the target inclusion reads p, not
an unrelated choice of morphism with the same endpoints. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory PointRecovery.Morita BoundedCoh BoundedQuotient StalkBounded CWArityRows31
open DiagonalTower (Chain Quasi)
open DiagonalClasses (cls_pick)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : Coh R}
variable (i : A.M →ₗ[R] B.M) (p : B.M →ₗ[R] C.M)
set_option autoImplicit false
set_option maxRecDepth 14500
set_option maxHeartbeats 2700000

local notation "T" => actualSYTable31 k (R:=R)
local notation "S" => actualSYReferenceSingularity31 k (R:=R)
local notation "P" => actualNativeTestPeriodicCat31 T

private def nativeGenericActualHZeroMatch85
    {O₀ : Type (u+1)} (L₀ : Table.{u,u,u+1} k O₀)
    {V W : O₀}
    (q : ((⟨V⟩ : Table.OriginalHZeroObj31 L₀) ⟶ ⟨W⟩)) (hq : IsIso q) :
    L₀.Match V W :=
  letI := hq
  Table.match_of_originalHZeroIso31 L₀ (asIso q)

private theorem nativeGenericActualHZeroMatchClass85
    {O₀ : Type (u+1)} (L₀ : Table.{u,u,u+1} k O₀) {V W : O₀}
    (q : ((⟨V⟩ : Table.OriginalHZeroObj31 L₀) ⟶ ⟨W⟩)) (hq : IsIso q) :
    Table.degreeZero (nativeGenericActualHZeroMatch85 k L₀ q hq).f = q := by
  unfold nativeGenericActualHZeroMatch85
  exact cls_pick _

def nativeSYStalkQProjectionArrow85 (h₀ : ∀ a, p (i a)=0) :
    (⟨ordinaryStalkCone31 i⟩ : Table.OriginalHZeroObj31 (T)) ⟶ ⟨object C⟩ :=
  ((nativeThetaHZeroFunctor31 k (R:=R)) ⋙ actualSYHZeroToTable31 k).map
    (show ordinaryStalkCone31 i ⟶ object C from ordinaryStalkConeProjection31 i p h₀)

private theorem nativeSYStalkQProjectionIso85
    (h₀ : ∀ a, p (i a)=0) (hi : Function.Injective i)
    (hp : Function.Surjective p) (hker : ∀ b, p b=0 → ∃ a, i a=b) :
    IsIso (nativeSYStalkQProjectionArrow85 k i p h₀) := by
  let q : ordinaryStalkCone31 i ⟶ object C := ordinaryStalkConeProjection31 i p h₀
  let F := nativeThetaHZeroFunctor31 k (R:=R)
  letI : IsIso (F.map q) := nativeThetaHZero_inverts_perfect31 k
    (actualCW73FirstDerivedHomInvariant31 k (R:=R)) q
    (quasiIso_le_perfectCone31 R q (ordinaryStalkConeProjection_quasi31 i p h₀ hi hp hker))
  exact inferInstanceAs (IsIso ((actualSYHZeroToTable31 k).map (F.map q)))

def nativeSYStalkQProjectionMatch85
    (h₀ : ∀ a, p (i a)=0) (hi : Function.Injective i)
    (hp : Function.Surjective p) (hker : ∀ b, p b=0 → ∃ a, i a=b) :
    (T).Match (ordinaryStalkCone31 i) (object C) :=
  nativeGenericActualHZeroMatch85 k (T) (V:=ordinaryStalkCone31 i) (W:=object C)
    (nativeSYStalkQProjectionArrow85 k i p h₀)
    (nativeSYStalkQProjectionIso85 k i p h₀ hi hp hker)

theorem nativeSYStalkQProjectionMatchClass85
    (h₀ : ∀ a, p (i a)=0) (hi : Function.Injective i)
    (hp : Function.Surjective p) (hker : ∀ b, p b=0 → ∃ a, i a=b) :
    Table.degreeZero (nativeSYStalkQProjectionMatch85 k i p h₀ hi hp hker).f =
      (actualSYReferenceFromBounded31 k (R:=R)).map
        (show ordinaryStalkCone31 i ⟶ object C from ordinaryStalkConeProjection31 i p h₀) :=
  nativeGenericActualHZeroMatchClass85 k (T) (V:=ordinaryStalkCone31 i) (W:=object C)
    (nativeSYStalkQProjectionArrow85 k i p h₀)
    (nativeSYStalkQProjectionIso85 k i p h₀ hi hp hker)

#print axioms nativeSYStalkQProjectionMatch85
#print axioms nativeSYStalkQProjectionMatchClass85
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
