import HigherReconstruction.D5GeoOddScale

/-!
Pass from a single corrected generator to all products, on the closed
fibre as well as the generic part. This is a parity-preserving
isomorphism of folded algebras, not a quasi-isomorphism of dg algebras.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
universe u
variable {K R S W W' : Type u} [Field K]
    [Ring R] [Algebra K R] [Ring S] [Algebra K S]
    [Ring W] [Algebra K W] [Ring W'] [Algebra K W']
    {X : Fold K R W} {Y : Fold K S W'} {φ : R ≃ₐ[K] S}

namespace Fold

def sandwiches (X : Fold K R W) (w : W) : Submodule K W :=
  Submodule.span K {z | ∃ a b : R, X.i a*w*X.i b=z}

theorem inside {w : W} (h : w ∈ X.B) : X.sandwiches w ≤ X.B := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,rfl⟩
  exact X.right (X.left a h) b

def RootCondition (Y : Fold K S W') (e : S) : Prop :=
  ∀ d : S, CentralUnit e d → ∃ s : Sˣ, (∀ v : W', Y.i s * v = v * Y.i s) ∧ d*(s:S)^2=e

end Fold

namespace EvenChange
variable (p : EvenChange X Y φ)

def Products : Prop := ∀ b ∈ X.B, ∀ c ∈ X.B, p.ψ b * p.ψ c = p.ψ (b*c)

theorem generate {w : W} (g : X.B ≤ X.sandwiches w)
    (law : ∀ b ∈ X.B, p.ψ b * p.ψ w = p.ψ (b*w)) : p.Products := by
  intro b hb c hc
  have gen := g hc
  clear hc
  unfold Fold.sandwiches at gen
  induction gen using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,d,rfl⟩ := hz
    rw [p.right,p.left,← mul_assoc b,← mul_assoc b,p.right,← mul_assoc,← mul_assoc,
      ← p.right b a,law _ (X.right hb a)]
  | zero => rw [map_zero,mul_zero,mul_zero,map_zero]
  | add x y _ _ hx hy => rw [map_add,mul_add,hx,hy,mul_add,map_add]
  | smul a x _ hx => rw [map_smul,mul_smul_comm,hx,mul_smul_comm,map_smul]

theorem multiplicative (h : p.Products) (x y : W) :
    p.ψ (x*y) = p.ψ x * p.ψ y := by
  obtain ⟨a,b,hb,rfl⟩ := X.split x
  obtain ⟨c,d,hd,rfl⟩ := X.split y
  simp only [add_mul,mul_add,map_add,p.left,p.right,p.marked,h b hb d hd]

def algebra (h : p.Products) : W ≃ₐ[K] W' where
  __ := p.ψ
  map_mul' := p.multiplicative h
  commutes' c := by
    change p.ψ (algebraMap K W c) = algebraMap K W' c
    rw [← X.i.commutes,p.marked,φ.commutes,Y.i.commutes]

theorem normalize {e : R} {w : W} (u : OddUnit X e w) (g : X.B ≤ X.sandwiches w)
    {f : W'} (k : OddUnit Y (φ e) f) (root : Y.RootCondition (φ e)) :
    ∃ s : Sˣ, ∃ hs : ∀ v : W', Y.i s * v = v * Y.i s, (p.adjusted s hs).Products := by
  obtain ⟨d,hd,eq⟩ := p.defect_unit u k
  obtain ⟨s,hs,h⟩ := root d hd
  refine ⟨s,hs,(p.adjusted s hs).generate g (fun _ hb => p.adjusted_generator s hs u ?_ hb)⟩
  rw [← eq,← map_mul,h]

theorem folded {e : R} {w : W} (u : OddUnit X e w) (g : X.B ≤ X.sandwiches w)
    {f : W'} (k : OddUnit Y (φ e) f) (root : Y.RootCondition (φ e)) :
    ∃ F : W ≃ₐ[K] W', (∀ r, F (X.i r) = Y.i (φ r)) ∧ (∀ z, F z ∈ Y.B ↔ z ∈ X.B) ∧
      ∃ s : Sˣ, (∀ v : W', Y.i s * v = v * Y.i s) ∧ ∀ b ∈ X.B, F b = Y.i s * p.ψ b := by
  obtain ⟨s,hs,h⟩ := p.normalize u g k root
  exact ⟨(p.adjusted s hs).algebra h,(p.adjusted s hs).marked,(p.adjusted s hs).odd,
    s,hs,fun _ hb => p.adjusted_formula s hs hb⟩

end EvenChange

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
