import HigherReconstruction.HHBCAnchorPath
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor
open BarTriangular BarCoderivation HHBarMap COS
universe u
variable {k : Type u} [Field k] {X Y : Live k}
  {F : ∀ X : Live k, Frame X}
  {I J : Type u} {uI : I} {uJ : J}
  {dI : Module.End k (Words k I)} {dJ : Module.End k (Words k J)}

/-- The three displayed arrows are the source transfer, actual strict edge
in dg word coordinates, and target reverse transfer. The marked read is only
a claim about representatives modulo boundaries in the target dg frame. -/
def forward (e : Edge X.val Y.val)
    (up : List (F X).I → Letters k I) (edge : List I → Letters k J)
    (down : List J → Letters k (F Y).I)
    (su : Strict (F X).unit uI up) (se : Strict uI uJ edge)
    (sd : Strict uJ (F Y).unit down)
    (gI : I → ℤ) (gJ : J → ℤ)
    (gu : Graded (F X).wt gI up) (ge : Graded gI gJ edge)
    (gd : Graded gJ (F Y).wt down)
    (bu : (expand up).comp (F X).d = dI.comp (expand up))
    (be : (expand edge).comp dI = dJ.comp (expand edge))
    (bd : (expand down).comp dJ = (F Y).d.comp (expand down))
    (C : Type u) [AddCommGroup C] [Module k C]
    (ι : C →ₗ[k] Letters k J) (cls : C →ₗ[k] (Π₀ i : ℤ, H Y.val i))
    (s : Letters k (F X).I →ₗ[k] C)
    (lift : ι.comp s = (unary edge).comp (unary up))
    (read : cls.comp s =
      (DFinsupp.mapRange.linearEquiv e.equiv).toLinearMap.comp (F X).mark.toLinearMap)
    (back : (unary down).comp ι = (F Y).mark.symm.toLinearMap.comp cls) :
    Move F (transport F (X:=X) (Y:=Y) ((Zigzag.nil X.val).fwd e)) where
  f := through (through up edge) down
  st := strict _ _ (strict _ _ su se) sd
  bar := chain _ _ _ _ _ (chain _ _ _ _ _ bu be) bd
  grade i := by
    rw [Anchor.bar,Anchor.bar]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply]
    have hd := LinearMap.congr_fun (expand_commutes_project down gJ (F Y).wt gd i)
      (expand edge (expand up x))
    have he := LinearMap.congr_fun (expand_commutes_project edge gI gJ ge i) (expand up x)
    have hu := LinearMap.congr_fun (expand_commutes_project up (F X).wt gI gu i) x
    simp only [LinearMap.comp_apply] at hd he hu
    rw [hd,he,hu]
  unary_eq := by
    rw [first,first,← lift,← LinearMap.comp_assoc,back,LinearMap.comp_assoc,read]
    simp [transport,Zigzag.equiv_fwd,Zigzag.equiv_nil]
    rfl
#print axioms forward
end HigherReconstruction.HHPrimitive.Anchor
end
