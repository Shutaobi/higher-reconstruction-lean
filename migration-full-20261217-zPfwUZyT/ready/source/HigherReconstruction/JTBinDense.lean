import HigherReconstruction.JTTopology
import HigherReconstruction.DGWeak

/-!
# Joint density in two tensor factors
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X Y : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
namespace Joint

variable {A B C P : Type u} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C] [AddCommGroup P] [Module k P]
  {J L : ℕ → Type u} [∀ i, AddCommGroup (J i)] [∀ i, Module k (J i)]
  [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
  {cut : ∀ n, A →ₗ[k] J n} {cut' : ∀ n, B →ₗ[k] L n}
  {ι κ : Type u}

theorem responsive_cont {f : Dual k V → Dual k W} (hf : Responsive f) :
    @Continuous _ _ (weak k V) (weak k W) f := by
  apply point_factor (fun l : Dual k V => fun v => l v)
    (fun l : Dual k W => fun w => l w) f
  intro w
  obtain ⟨v,hv⟩ := hf w
  exact ⟨v,id,hv⟩

namespace Display
variable {f : A →ₗ[k] Dual k V} {g : B →ₗ[k] Dual k W}
    {D : View A P J} {E : View B C L}

theorem binary (d : Display cut D) (h : Tests cut f)
    (e : Display cut' E) (h' : Tests cut' g)
    (F : P → C → Dual k X) (G : Dual k V → Dual k W → Dual k X)
    (hc : letI := D.topology; letI := E.topology
          @Continuous (P × C) _ inferInstance (weak k X) (fun z => F z.1 z.2))
    (hl : ∀ y, Responsive (fun x => G x y))
    (hr : ∀ x, Responsive (G x))
    (ha : ∀ x y, F (D.put x) (E.put y) =
      G (d.iso h (D.put x)) (e.iso h' (E.put y))) (x : P) (y : C) :
    F x y = G (d.iso h x) (e.iso h' y) := by
  letI := D.topology
  letI := E.topology
  letI := weak k V
  letI := weak k W
  letI := weak k X
  have c₁ (a : C) : Continuous (fun b => F b a) :=
    hc.comp (continuous_id.prodMk continuous_const)
  have c₂ (a : P) : Continuous (F a) :=
    hc.comp (continuous_const.prodMk continuous_id)
  exact d.ext h (c₁ y) ((responsive_cont (hl (e.iso h' y))).comp (d.continuous h))
    (fun a => e.ext h' (c₂ (D.put a))
      ((responsive_cont (hr (d.iso h (D.put a)))).comp (e.continuous h'))
      (ha a) y) x

#print axioms binary
end Display
end Joint
end HigherReconstruction.PCDual
