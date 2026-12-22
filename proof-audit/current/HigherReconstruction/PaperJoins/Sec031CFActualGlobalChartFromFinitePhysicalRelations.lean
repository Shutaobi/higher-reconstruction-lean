import HigherReconstruction.PaperJoins.Sec031CFMomentScalarCoe
import HigherReconstruction.DiagonalAngularStarAnalytic

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeMomentSingleDonor31
open Star
open scoped Classical BigOperators
variable {K : Type} [Field K] [LinearOrder K] [CharZero K]

/-- One original Star.Analytic, for every arity at once. In the physical
specialization K=ℝ, τ=2π and w are the actual normalized signed CF moments
in the native frame. rel is their finite linear consistency on the original
densities (including the positive one-star kernel at Option.none).
No Seven, other analytic object, or claim about arbitrary test integrals. -/
theorem actual_global_chart31 (pos : (0:K) < 1) (τ : K) (hτ : τ ≠ 0)
    (w : (b m : ℕ) → Top b m → K)
    (rel : ∀ b m c, rows K b m c = 0 → masses τ (w b m) c = 0) :
    ∃ A : Star.Analytic K K, A.τ = τ ∧ A.scalar = RingHom.id K ∧
      (∀ b m, ∃ J : LinearMap.range (rows K b m) →ₗ[K] K,
        ∀ z : LinearMap.range (rows K b m), A.chart b m z.val = J z) ∧
      ∀ b m (s : Top b m), (A.volumes b m).weight (frame s) = w b m s := by
  classical
  have localC (b m : ℕ) : ∃ C : T K b m → K, C 0 = 0 ∧ (∀ f, C (-f) = -C f) ∧
      C (dens none) = valAt τ (w b m) none ∧
      (∃ J : LinearMap.range (rows K b m) →ₗ[K] K,
        ∀ z : LinearMap.range (rows K b m), C z.val = J z) ∧
      ∀ (h0 : C 0 = 0) (s : Top b m), (chartMeasure τ C h0).weight (frame s) = w b m s := by
    obtain ⟨J,C,h0,hJ,hn,hs,hw⟩ := actual_chart τ hτ (w b m) (rel b m)
    exact ⟨C,h0,hn,hs,⟨J,hJ⟩,fun _ s => hw s⟩
  choose C hC using localC
  have hz (b m : ℕ) : C b m 0 = 0 := (hC b m).1
  have star (n : ℕ) : (n.factorial : K) * C 0 n (fun x => kernel (project x)) = τ^n := by
    have hs : C 0 n (fun x => kernel (project x)) = τ^n / (n.factorial : K) := by
      simpa only [dens, valAt, if_pos rfl, kernel, cauchy, project] using (hC 0 n).2.2.1
    rw [hs, mul_comm]
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  let axis (f : K → K) : K := C 0 1 (fun x => f (project x 0))
  have ha : axis cauchy = τ := by simpa [axis,kernel] using star 1
  let whole (n : ℕ) (f : (Fin n → K) → K) : K :=
    ∑ σ : Equiv.Perm (Fin n), C 0 n (fun x => f (project x ∘ σ))
  have hp (n : ℕ) (f : (Fin n → K) → K) (σ : Equiv.Perm (Fin n)) :
      whole n (fun x => f (x ∘ σ)) = whole n f := by
    let v (ρ : Equiv.Perm (Fin n)) := C 0 n (fun x => f (project x ∘ ρ))
    change (∑ ρ, v (ρ*σ)) = ∑ ρ, v ρ
    exact Equiv.sum_comp (Equiv.mulRight σ) v
  have hk (n : ℕ) : whole n kernel = (n.factorial:K) * C 0 n (fun x => kernel (project x)) := by
    have e (σ : Equiv.Perm (Fin n)) :
        (fun x : OpenChart K 0 n => kernel (project x ∘ σ)) = (fun x => kernel (project x)) :=
      funext fun x => kernel_reorder (project x) σ
    simp only [whole,e,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  have hd (n : ℕ) : whole n distinctKernel = whole n kernel := by
    unfold whole
    apply Finset.sum_congr rfl
    intro σ _
    apply congrArg (C 0 n)
    funext x
    exact if_pos (x.property.2.2.injective.comp σ.injective)
  have hr (n : ℕ) : whole n chamber = C 0 n (fun x => kernel (project x)) := by
    let v (σ : Equiv.Perm (Fin n)) := C 0 n (fun x => chamber (project x ∘ σ))
    change (∑ σ, v σ) = _
    calc
      _ = v 1 := by
        apply Finset.sum_eq_single
        · intro σ _ hn
          have off : (fun x : OpenChart K 0 n => chamber (project x ∘ σ)) = 0 := by
            funext x
            have hx : StrictMono (project x) := x.property.2.2
            obtain ⟨ρ,_,hu⟩ := sorted_perm (project x) hx.injective
            have h1 : (1 : Equiv.Perm (Fin n)) = ρ := hu 1 (by simpa using hx)
            exact if_neg (fun h => hn ((hu σ h).trans h1.symm))
          exact (congrArg (C 0 n) off).trans (hz 0 n)
        · intro h
          exact (h (Finset.mem_univ _)).elim
      _ = _ := by
        apply congrArg (C 0 n)
        funext x
        have hx : StrictMono (project x) := x.property.2.2
        simp [chamber,hx]
  have hs (n : ℕ) : whole n (fun x => ∑ σ : Equiv.Perm (Fin n), chamber (x ∘ σ)) =
      ∑ σ : Equiv.Perm (Fin n), whole n (fun x => chamber (x ∘ σ)) := by
    rw [show (fun x : Fin n → K => ∑ σ : Equiv.Perm (Fin n), chamber (x ∘ σ)) =
      distinctKernel from funext chamber_partition, hd n, hk n]
    simp only [hp,hr,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  let A : Star.Analytic K K :=
    { positive := pos, τ := τ, nonzero := hτ, scalar := RingHom.id K
      chart := C, zero := hz, negative := fun b m => (hC b m).2.1
      axis := axis, one_axis := ha, whole := whole
      fubini := fun n => (hk n).trans ((star n).trans (congrArg (fun t : K => t^n) ha).symm)
      diagonal_null := hd, sum_integral := hs, symmetry := fun n => hp n chamber
      restriction := hr }
  exact ⟨A,rfl,rfl,fun b m => (hC b m).2.2.2.1,
    fun b m s => (hC b m).2.2.2.2 (hz b m) s⟩

#print axioms actual_global_chart31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeMomentSingleDonor31
end
