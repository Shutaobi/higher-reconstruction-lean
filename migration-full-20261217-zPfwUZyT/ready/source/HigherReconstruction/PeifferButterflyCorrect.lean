import HigherReconstruction.PeifferButterflyLane

/-!
# Straighten the graph using exactly the binary Taylor coefficient

With our suspension convention m₃=−γ, so d₂f₂=γ₂−ψγ₁.
Subtracting ι₂f₂ from the second lift makes the two *cochains*
match, not merely their classes. The degree-zero section is unchanged.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Butterfly
open PeifferLinear PeifferBridge TwoTerm
universe u
variable {k A B Λ Γ U V : Type u} [Field k]
  [Ring A] [Ring B] [Ring Λ] [Ring Γ] [Algebra k A] [Algebra k B] [Algebra k Λ] [Algebra k Γ]
  [AddCommGroup U] [AddCommGroup V] [Module k U] [Module k V]
  {X : Extension k A Λ U} {Y : Extension k B Γ V}

variable {M N C D : Type u} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  [CommRing C] [CommRing D] [Module C M] [Module D N]
  [SMulCommClass C k M] [SMulCommClass D k N]
  {a : FixedPhi.Actions k C A M} {b : FixedPhi.Actions k D B N}
  {s : X.Choice} {r : Y.Choice}
  (p : Coefficients X s a) (q : Coefficients Y r b)
  (f : FixedPhi.FirstIso (minimal p s) (minimal q r))

def corrected : Y.Choice where
  σ := r.σ
  lift := r.lift
  unital := r.unital
  v := r.v - (Fixed.cochain f).compr₂ (ι q)
  defect i j := by
    change Y.bd (r.v i j - ι q (f.binary i j)) = _
    rw [map_sub,kernel_ι,sub_zero,r.defect]
  normL i := by
    change r.v 1 i - ι q (f.binary 1 i) = _
    rw [r.normL,f.normal.one1,map_zero,sub_zero]
  normR i := by
    change r.v i 1 - ι q (f.binary i 1) = _
    rw [r.normR,f.normal.one2,map_zero,sub_zero]

theorem corrected_σ : (corrected p q f).σ = r.σ := rfl

theorem corrected_v (i j : B) :
    (corrected p q f).v i j = r.v i j - ι q (f.binary i j) := rfl

theorem into_gamma (i j l : A) :
    ι p ((p.cycle s).val i j l) = gamma X.act s.σ (fun x y => s.v x y) i j l := by
  rw [p.cycle_formula,ι,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  rfl

theorem corrected_gamma (i j l : B) :
    gamma Y.act (corrected p q f).σ (fun x y => (corrected p q f).v x y) i j l =
      ι q ((q.cycle r).val i j l - FixedPhi.d2 b.left b.right f.binary i j l) := by
  rw [map_sub,into_gamma]
  simp only [gamma,corrected_σ,corrected_v,FixedPhi.d2,FixedPhi.Actions.left,
    FixedPhi.Actions.right,map_add,map_sub,ι_left q r,ι_right q r]
  abel

theorem prescribed (i j l : A) :
    (q.cycle r).val (f.h0 i) (f.h0 j) (f.h0 l) -
        FixedPhi.d2 b.left b.right f.binary (f.h0 i) (f.h0 j) (f.h0 l) =
      f.unary.e ((p.cycle s).val i j l) := by
  rw [f.arity3,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,
    FixedPhi.CoefficientEquiv.push3,AlgEquiv.symm_apply_apply,AlgEquiv.symm_apply_apply,
    AlgEquiv.symm_apply_apply]
  change (q.cycle r).val (f.h0 i) (f.h0 j) (f.h0 l) -
      (f.unary.e (-(p.cycle s).val i j l) - (-(q.cycle r).val (f.h0 i) (f.h0 j) (f.h0 l))) = _
  rw [map_neg]
  abel

theorem compare_gamma (i j l : A) :
    gamma Y.act (corrected p q f).σ (fun x y => (corrected p q f).v x y)
      (f.h0 i) (f.h0 j) (f.h0 l) = ι q (f.unary.e ((p.cycle s).val i j l)) := by
  rw [corrected_gamma,prescribed]

#print axioms corrected
#print axioms compare_gamma
end HigherReconstruction.PeifferBar.Butterfly

