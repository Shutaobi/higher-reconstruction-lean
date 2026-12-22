import HigherReconstruction.CompletedBarAugmentedCone

/-!
# Transport of an acyclic comparison cone across a change of scalars

One side is a complex of R-modules, the other is the explicitly signed
complex of k-vector spaces. Additive equivalences already suffice for
the acyclicity transfer; no identification of the scalar actions needed.
-/
noncomputable section
namespace HigherReconstruction.PCTensor.Transfer
open HigherReconstruction.CompletedBarAugmentedCone
open HigherReconstruction.CompletedBarFlatComplex
universe u
variable {R k : Type u} [CommRing R] [CommRing k]
  {A B X Y : ℕ → Type u}
  [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
  [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
  [∀ n, AddCommGroup (X n)] [∀ n, Module k (X n)]
  [∀ n, AddCommGroup (Y n)] [∀ n, Module k (Y n)]
variable {dA : ∀ n, A (n+1) →ₗ[R] A n} {dB : ∀ n, B (n+1) →ₗ[R] B n}
  {dX : ∀ n, X (n+1) →ₗ[k] X n} {dY : ∀ n, Y (n+1) →ₗ[k] Y n}

theorem acyclic (d : ∀ n, A (n+1) →ₗ[R] A n) (d' : ∀ n, X (n+1) →ₗ[k] X n)
    (E : ∀ n, A n ≃+ X n)
    (he : ∀ n x, E n (d n x) = d' n (E (n+1) x))
    (h : Acyclic A d) : Acyclic X d' := by
  constructor
  · intro x
    obtain ⟨a,rfl⟩ := (E 0).surjective x
    obtain ⟨b,rfl⟩ := h.top a
    exact ⟨E 1 b,(he 0 b).symm⟩
  · intro n x
    obtain ⟨a,rfl⟩ := (E (n+1)).surjective x
    constructor
    · intro hx
      have ha := (E n).injective ((he n a).trans (hx.trans (map_zero _).symm))
      obtain ⟨b,hb⟩ := (h.step n a).mp ha
      exact ⟨E (n+2) b,(he (n+1) b).symm.trans (congrArg _ hb)⟩
    · rintro ⟨y,hy⟩
      obtain ⟨b,rfl⟩ := (E (n+2)).surjective y
      have hb := (E (n+1)).injective ((he (n+1) b).trans hy)
      rw [← he,(h.step n a).mpr ⟨b,hb⟩,map_zero]

variable (f : ChainMap A B dA dB) (g : ChainMap X Y dX dY)
variable (E : ∀ n, A n ≃+ X n) (F : ∀ n, B n ≃+ Y n)

def comparison : ∀ n, Cone A B n ≃+ Cone X Y n
  | 0 => F 0
  | n+1 => (E n).prodCongr (F (n+1))

theorem comparison_d
    (he : ∀ n x, E n (dA n x) = dX n (E (n+1) x))
    (hf : ∀ n x, F n (dB n x) = dY n (F (n+1) x))
    (h : ∀ n x, F n (f.f n x) = g.f n (E n x))
    (n : ℕ) (x : Cone A B (n+1)) :
    comparison E F n (coneD f n x) = coneD g n (comparison E F (n+1) x) := by
  change A n × B (n+1) at x
  obtain ⟨a,b⟩ := x
  cases n with
  | zero =>
    change F 0 (f.f 0 a + dB 0 b) = g.f 0 (E 0 a) + dY 0 (F 1 b)
    rw [map_add,h,hf]
  | succ n =>
    change (E n (-dA n a), F (n+1) (f.f (n+1) a + dB (n+1) b)) =
      (-dX n (E (n+1) a),g.f (n+1) (E (n+1) a) + dY (n+1) (F (n+2) b))
    rw [map_neg,he,map_add,h,hf]

theorem cone_transfer
    (he : ∀ n x, E n (dA n x) = dX n (E (n+1) x))
    (hf : ∀ n x, F n (dB n x) = dY n (F (n+1) x))
    (h : ∀ n x, F n (f.f n x) = g.f n (E n x))
    (hcone : Acyclic (Cone A B) (coneD f)) :
    Acyclic (Cone X Y) (coneD g) :=
  acyclic (coneD f) (coneD g) (comparison E F) (comparison_d f g E F he hf h) hcone

#print axioms acyclic
#print axioms comparison_d
#print axioms cone_transfer
end HigherReconstruction.PCTensor.Transfer

