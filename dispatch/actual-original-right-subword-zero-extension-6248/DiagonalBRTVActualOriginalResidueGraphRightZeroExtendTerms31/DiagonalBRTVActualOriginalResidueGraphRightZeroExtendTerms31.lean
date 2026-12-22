import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphRightSubwordMap31
import HigherReconstruction.DiagonalWalkCoeffs

/-! Raw degreewise zero-extension of terms from the actual right
table to the same original residue graph. On a right image it
returns the literal input coefficient. Slot linearity and
differential commutation are separate questions. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R)
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "J" => Table.Graph.right (F)
local notation "D" => S.supported.dg

variable {r n : ℤ}

def originalResidueGraphRightSubwordValue31 {X Y : S.supported.Obj}
    (f : TermsAt (D) r) (W : Table.Walk (G) (.inr X) (.inr Y)) (h : W.deg+r=n) :
    Option (originalResidueGraphRightSubword31 S X (.inr Y) W) → ((D).hom X Y).X n
  | none => 0
  | some U => f U.val (by
      have e : (U.val.map (J)).deg=W.deg :=
        congrArg (fun w : Table.Walk (G) (.inr X) (.inr Y) => w.deg) U.property
      calc U.val.deg+r = (U.val.map (J)).deg+r := congrArg (·+r) (deg_map (J) U.val).symm
           _ = W.deg+r := congrArg (·+r) e
           _ = n := h)

def originalResidueGraphRightZeroExtendTerms31 (f : TermsAt (D) r) : TermsAt (G) r := by
  intro x y n W h
  cases x with
  | inl i => exact 0
  | inr X =>
    cases y with
    | inl i => exact 0
    | inr Y =>
      exact originalResidueGraphRightSubwordValue31 S f W h
        (originalResidueGraphFindRightSubword31 S W)

theorem originalResidueGraphRightZeroExtendTerms_map31 {X Y : S.supported.Obj}
    (f : TermsAt (D) r) (U : Table.Walk (D) X Y) (h : U.deg+r=n) :
    originalResidueGraphRightZeroExtendTerms31 S f (U.map (J)) (by rw [deg_map,h]) =
      (show ((G).hom (.inr X) (.inr Y)).X n from f U h) := by
  have h' : (U.map (J)).deg+r=n := by rw [deg_map,h]
  change originalResidueGraphRightSubwordValue31 S f (U.map (J)) h'
      (originalResidueGraphFindRightSubword31 S (U.map (J))) = _
  exact (congrArg (originalResidueGraphRightSubwordValue31 S f (U.map (J)) h')
    (originalResidueGraphRightSubword_map31 S U)).trans rfl

#print axioms originalResidueGraphRightZeroExtendTerms31
#print axioms originalResidueGraphRightZeroExtendTerms_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
