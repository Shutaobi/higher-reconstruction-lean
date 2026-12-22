import HigherReconstruction.PaperJoins.Sec031NativeCFPhysicalRows

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeMomentSingleDonor31
open NativeEdgeOrder31
open scoped Classical BigOperators
variable {K : Type} [Field K]

private def lin {ι V : Type} [Fintype ι] [AddCommGroup V] [Module K V]
    (v : ι → V) : (ι → K) →ₗ[K] V where
  toFun c := ∑ i, c i • v i
  map_add' c d := by
    change (∑ i, (c i+d i) • v i) = (∑ i, c i • v i) + (∑ i, d i • v i)
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    change (∑ i, (r*c i) • v i) = r • ∑ i, c i • v i
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_smul r (c i) (v i))

private theorem basis_read {ι V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module K V]
    (v : ι → V) (i : ι) : lin (K:=K) v (fun j => if j=i then 1 else 0) = v i := by
  change (∑ j, (if j=i then (1:K) else 0) • v j) = _
  simp [ite_smul]

private theorem factor {X V : Type} [AddCommGroup X] [Module K X] [AddCommGroup V] [Module K V]
    (L : X →ₗ[K] V) (A : X →ₗ[K] K) (h : ∀ c, L c=0 → A c=0) :
    ∃ J : LinearMap.range L →ₗ[K] K, ∀ c, J (L.rangeRestrict c) = A c := by
  let p (z : LinearMap.range L) : X := Classical.choose (LinearMap.mem_range.mp z.property)
  have hp (z : LinearMap.range L) : L (p z) = z.val :=
    Classical.choose_spec (LinearMap.mem_range.mp z.property)
  have eqA {u v : X} (e : L u = L v) : A u = A v := by
    apply sub_eq_zero.mp
    rw [← A.map_sub]
    exact h (u-v) (by rw [L.map_sub, e, sub_self])
  let J : LinearMap.range L →ₗ[K] K :=
    { toFun := fun z => A (p z)
      map_add' := fun x y => (eqA (u:=p (x+y)) (v:=p x+p y) (by
        simp only [hp, map_add]
        rfl)).trans (A.map_add _ _)
      map_smul' := fun r x => (eqA (u:=p (r • x)) (v:=r • p x) (by
        simp only [hp, map_smul]
        rfl)).trans (A.map_smul _ _) }
  exact ⟨J, fun c => eqA (hp (L.rangeRestrict c))⟩

variable [LinearOrder K] {b m : ℕ}
local instance (b m : ℕ) : Fintype (Option (Top b m)) := Fintype.ofFinite _
abbrev T (K : Type) [Field K] [LinearOrder K] (b m : ℕ) := OpenChart K b m → K
def dens : Option (Top b m) → T K b m
  | some s => fun x => (cfFieldMatrix (frame s) x.val).det
  | none => if b=0 then fun x => ∏ j : Fin m, (2:K) / (x.val (.inr j)^2+1) else 0
omit [LinearOrder K] in
def valAt (τ : K) (w : Top b m → K) : Option (Top b m) → K
  | some s => τ^(2*b+m)*w s
  | none => if b=0 then τ^m/(m.factorial:K) else 0
def rows (K : Type) [Field K] [LinearOrder K] (b m : ℕ) :=
  lin (K:=K) (dens (K:=K) (b:=b) (m:=m))
omit [LinearOrder K] in
def masses (τ : K) (w : Top b m → K) := lin (K:=K) (valAt τ w)
def chartMeasure (τ : K) (C : T K b m → K) (h : C 0=0) : Measure K K b m where
  integrate f := C f / τ^Fintype.card (Slot b m)
  zero := by rw [h, zero_div]
  scalar := RingHom.id K

theorem actual_chart (τ : K) (hτ : τ≠0) (w : Top b m → K)
    (h : ∀ c, rows K b m c=0 → masses τ w c=0) :
    ∃ (J : LinearMap.range (rows K b m) →ₗ[K] K) (C : T K b m → K) (h0 : C 0=0),
      (∀ z : LinearMap.range (rows K b m), C z.val=J z) ∧ (∀ f, C (-f) = -C f) ∧
      C (dens none)=valAt τ w none ∧ ∀ s : Top b m, (chartMeasure τ C h0).weight (frame s)=w s := by
  classical
  let L := rows K b m
  let A := masses τ w
  obtain ⟨J, hJ⟩ := factor L A h
  let C (f : T K b m) := if hf : f ∈ LinearMap.range L then J ⟨f,hf⟩ else 0
  have on (z : LinearMap.range L) : C z.val = J z := by
    dsimp only [C]; rw [dif_pos z.property]
  have coeff (c) : C (L c) = A c := (on (L.rangeRestrict c)).trans (hJ c)
  have h0 : C 0=0 := by simpa only [map_zero] using coeff 0
  have neg (f : T K b m) : C (-f) = -C f := by
    by_cases hf : f ∈ LinearMap.range L
    · obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hf
      exact (congrArg C (map_neg L c).symm).trans
        ((coeff (-c)).trans ((map_neg A c).trans (congrArg Neg.neg (coeff c)).symm))
    · have hn : -f ∉ LinearMap.range L := fun hn => hf (by
        simpa only [neg_neg] using ((LinearMap.range L).neg_mem hn))
      simp only [C, dif_neg hn, dif_neg hf, neg_zero]
  have read (i : Option (Top b m)) : C (dens i) = valAt τ w i :=
    ((congrArg C (basis_read (K:=K) (dens (K:=K) (b:=b) (m:=m)) i)).symm.trans
      (coeff (fun j => if j=i then 1 else 0))).trans (basis_read (K:=K) (valAt τ w) i)
  refine ⟨J,C,h0,on,neg,read none,fun s => ?_⟩
  rw [framed_cf_weight]
  change C (dens (some s)) / τ^Fintype.card (Slot b m) = w s
  rw [read (some s)]
  change τ^(2*b+m)*w s / τ^Fintype.card (Slot b m) = w s
  rw [(Fintype.card_congr (cfChartOrder b m)).trans (Fintype.card_fin _)]
  exact (div_eq_iff (pow_ne_zero _ hτ)).2 (mul_comm _ _)

#print axioms actual_chart
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeMomentSingleDonor31
end
