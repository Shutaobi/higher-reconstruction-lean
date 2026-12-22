import HigherReconstruction.D5GeoSerre
import HigherReconstruction.PeifferNodeLocalBase
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! # Integral closure descends to the node
Use the same monic-polynomial/fraction-field definition as in §8.
The only input for this step is normality of the regular formal disk
k[[s]][[b]][[a]] (Stacks 032C, 0AG0, 0AFV). -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open D5Contact.Formal.Geometry.Height
universe u
variable {R S k : Type u} [CommRing R] [CommRing S]

theorem normal_pull [IsDomain R] [IsDomain S] (j : R →+* S)
    (inj : Function.Injective j)
    (sat : ∀ a b : R, b ≠ 0 → ∀ y : S, j a = y*j b → ∃ t : R, j t = y)
    (h : Normal S) : Normal R := by
  refine ⟨inferInstance,?_⟩
  intro z F monic e
  let i := (algebraMap S (FractionRing S)).comp j
  have hi : Function.Injective i := (IsFractionRing.injective S (FractionRing S)).comp inj
  let f : FractionRing R →+* FractionRing S := IsFractionRing.lift hi
  have eq (a : R) : f (algebraMap R (FractionRing R) a) = i a :=
    IsFractionRing.lift_algebraMap hi a
  have g : (F.map j).eval₂ (algebraMap S (FractionRing S)) (f z) = 0 := by
    rw [Polynomial.eval₂_map,show (algebraMap S (FractionRing S)).comp j =
      f.comp (algebraMap R (FractionRing R)) from RingHom.ext (fun a => (eq a).symm),
      ← Polynomial.hom_eval₂,e,map_zero]
  obtain ⟨y,hy⟩ := h.2 _ _ (monic.map j) g
  obtain ⟨a,b,hb,d⟩ := IsFractionRing.div_surjective (A:=R) z
  have nz : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have eb : i b ≠ 0 := fun he => nz (hi (he.trans (map_zero i).symm))
  have ey : j a = y*j b := by
    apply IsFractionRing.injective S (FractionRing S)
    rw [map_mul]
    rw [←d,map_div₀,eq,eq] at hy
    exact (div_eq_iff eb).mp hy.symm
  obtain ⟨t,ht⟩ := sat a b nz y ey
  refine ⟨t,f.injective ?_⟩
  rw [eq,←hy]
  exact congrArg (algebraMap S (FractionRing S)) ht

variable [Field k] [Algebra k S]
theorem Reflection.normal [IsDomain S] (r : Reflection k S) (h : Normal S) :
    Normal r.base := by
  apply normal_pull (algebraMap r.base S) (fun _ _ e => Subtype.ext e) _ h
  intro a b hb y e
  change a.val = y*b.val at e
  have nz : b.val ≠ 0 := fun z => hb (Subtype.ext z)
  have p := congrArg r.σ e
  rw [map_mul,r.fixed,r.fixed] at p
  exact ⟨⟨y,mul_right_cancel₀ nz (p.symm.trans e)⟩,rfl⟩

theorem node_normal (k : Type u) [Field k] (disk : Normal (Triple k)) :
    Normal (Fixed k) := (reflection k).normal disk

#print axioms normal_pull
#print axioms node_normal
end HigherReconstruction.ResidueDual.Node
