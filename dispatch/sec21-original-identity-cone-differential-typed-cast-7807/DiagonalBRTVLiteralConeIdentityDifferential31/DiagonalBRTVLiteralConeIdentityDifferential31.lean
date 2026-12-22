import HigherReconstruction.DiagonalBRTVLiteralConeIdentityRowsCheck31

/-! Exact original identity row differential and the transported zero
at degree (-1)+1=0. The transport is the explicit cast in the native
identity-lift equation; it is not a raw addition of different grades. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
variable (Q T : Factor A f) {g : Matrix T.size.idx Q.size.idx A}
  (h : g ∈ Q.size.entries T.size A 0) (hg : T.D*g=g*Q.D)
private abbrev literalConeIdDiffTable31 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalConeIdDiffTable31 φ f
local notation "C₀" => (ULift.up (Factor.literalConeFactor31 Q T g h hg) : Label f)
local notation "t₀" => literalConeTest31 φ Q T h hg
local notation "D₀" => literalConeIdDomain31 φ Q T h hg
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalConeIdReadRows_d31 :
    (D₀).d 0 (literalConeIdReadRows31 φ Q T h hg) = 0 := by
  apply literalConeCheck_injective31 φ Q T h hg (C₀) (0+1)
  calc
    _ = ((L₀).hom (C₀) (C₀)).d 0 (((t₀).check (C₀)).app 0 (literalConeIdReadRows31 φ Q T h hg)) :=
      (((t₀).check (C₀)).comm 0 (literalConeIdReadRows31 φ Q T h hg)).symm
    _ = ((L₀).hom (C₀) (C₀)).d 0 ((L₀).id (C₀)) :=
      congrArg (((L₀).hom (C₀) (C₀)).d 0) (literalConeIdReadRows_check31 φ Q T h hg)
    _ = 0 := (L₀).closed (C₀)
    _ = _ := (map_zero (((t₀).check (C₀)).app (0+1))).symm

theorem literalConeIdBoundaryZero31 :
    cast (congrArg ((L₀).hom (C₀) (C₀)).X (show (-1:ℤ)+1=0 by decide))
      (((L₀).hom (C₀) (C₀)).d (-1) (0 : ((L₀).hom (C₀) (C₀)).X (-1))) =
      (0 : ((L₀).hom (C₀) (C₀)).X 0) := by
  let E := (L₀).hom (C₀) (C₀)
  let e : (-1:ℤ)+1=0 := by decide
  have hzero {i j : ℤ} (hij : i=j) :
      cast (congrArg E.X hij) (0 : E.X i) = (0 : E.X j) := by
    cases hij
    rfl
  have hd : E.d (-1) (0 : E.X (-1)) = (0 : E.X ((-1:ℤ)+1)) :=
    map_zero (E.d (-1))
  exact (congrArg (cast (congrArg E.X e)) hd).trans (hzero e)

#print axioms literalConeIdReadRows_d31
#print axioms literalConeIdBoundaryZero31
end HigherReconstruction.PointRecovery.Morita.Z2
end
