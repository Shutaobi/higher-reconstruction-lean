import HigherReconstruction.PaperJoins.Sec081D5OriginalCornerNakayama
import HigherReconstruction.PaperJoins.Sec081D5SixCharactersThroughEpi
import Mathlib.RingTheory.Ideal.Operations

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
universe u
open IsLocalRing

private theorem mapMaxEnd22 {R X Y : Type u} [CommRing R] [IsLocalRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (f : X →ₗ[R] Y) {x : X} (hx : x ∈ maximalIdeal R • (⊤ : Submodule R X)) :
    f x ∈ maximalIdeal R • (⊤ : Submodule R Y) := by
  refine Submodule.smul_induction_on
    (p := fun z => f z ∈ maximalIdeal R • (⊤ : Submodule R Y)) hx ?_ ?_
  · intro r hr z _
    rw [f.map_smul]
    exact Submodule.smul_mem_smul hr (show f z ∈ (⊤ : Submodule R Y) from trivial)
  · intro a b ha hb
    rw [f.map_add]
    exact (maximalIdeal R • (⊤ : Submodule R Y)).add_mem ha hb

/-- The ideal is literally the scalar submodule m_R End_R(W). We do not
replace End(W)/m End(W) by End(W/mW). -/
def physicalEndMax22 (R W : Type u) [CommRing R] [IsLocalRing R]
    [AddCommGroup W] [Module R W] : Ideal (Module.End R W) where
  carrier := ↑(maximalIdeal R • (⊤ : Submodule R (Module.End R W)))
  zero_mem' := (maximalIdeal R • (⊤ : Submodule R (Module.End R W))).zero_mem
  add_mem' := (maximalIdeal R • (⊤ : Submodule R (Module.End R W))).add_mem
  smul_mem' b _a ha := mapMaxEnd22 (LinearMap.mulLeft R b) ha

instance physicalEndMaxTwoSided22 (R W : Type u) [CommRing R] [IsLocalRing R]
    [AddCommGroup W] [Module R W] : (physicalEndMax22 R W).IsTwoSided where
  mul_mem_of_left b ha := mapMaxEnd22 (LinearMap.mulRight R b) ha

abbrev physicalEndFibre22 (R W : Type u) [CommRing R] [IsLocalRing R]
    [AddCommGroup W] [Module R W] := (Module.End R W) ⧸ physicalEndMax22 R W

abbrev physicalEndResidue22 (R W : Type u) [CommRing R] [IsLocalRing R]
    [AddCommGroup W] [Module R W] : Module.End R W →+* physicalEndFibre22 R W :=
  Ideal.Quotient.mk (physicalEndMax22 R W)

private def cornerCompress22 {R P W : Type u} [CommRing R]
    [AddCommGroup P] [Module R P] [AddCommGroup W] [Module R W]
    (j : P →ₗ[R] W) (s : W →ₗ[R] P) : Module.End R W →ₗ[R] Module.End R P where
  toFun b := s.comp (b.comp j)
  map_add' a b := LinearMap.ext fun x => s.map_add (a (j x)) (b (j x))
  map_smul' r b := LinearMap.ext fun x => s.map_smul r (b (j x))

private theorem cornerCompressPow22 {R P W : Type u} [CommRing R]
    [AddCommGroup P] [Module R P] [AddCommGroup W] [Module R W]
    (j : P →ₗ[R] W) (s : W →ₗ[R] P) (split : s.comp j = LinearMap.id)
    (a : Module.End R P) (n : ℕ) :
    cornerCompress22 j s ((j.comp (a.comp s)) ^ n) = a ^ n := by
  let w := j.comp (a.comp s)
  have back (y : P) : s (j y) = y := DFunLike.congr_fun split y
  have iter (t : ℕ) : ∀ x : P, (w ^ t) (j x) = j ((a ^ t) x) := by
    induction t with
    | zero => intro x; rfl
    | succ t ih =>
        intro x
        rw [pow_succ' w t, pow_succ' a t]
        change j (a (s ((w ^ t) (j x)))) = j (a ((a ^ t) x))
        rw [ih x, back]
  apply LinearMap.ext
  intro x
  change s ((w ^ n) (j x)) = (a ^ n) x
  exact (congrArg s (iter n x)).trans (back _)

/-- Direct supplier of V5.small for each of the six original split physical
summands, using only the residue epimorphism, all six surviving projectors and
the common nil kernel on its source. The global characters are constructed,
not postulated. No quotient through the stable/free-vertex algebra is taken. -/
theorem originalSixPhysicalCornerSmall22
    {K R W D : Type u} [Field K] [CommRing R] [IsLocalRing R]
    [AddCommGroup W] [Module R W] [Ring D] [Algebra K D]
    (P : ClosedFibreVertex22 → Type u) [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    (j : ∀ i, P i →ₗ[R] W) (s : ∀ i, W →ₗ[R] P i)
    (split : ∀ i, (s i).comp (j i) = LinearMap.id)
    (χ : ClosedFibreVertex22 → D →ₐ[K] K) (e : ClosedFibreVertex22 → D)
    (label : ∀ l i, χ l (e i) = if i = l then 1 else 0)
    (nil : ∀ d : D, (∀ l, χ l d = 0) → IsNilpotent d)
    (q : D →+* physicalEndFibre22 R W) (onto : Function.Surjective q)
    (mark : ∀ i, q (e i) = physicalEndResidue22 R W ((j i).comp (s i)))
    (live : ∀ i, physicalEndResidue22 R W ((j i).comp (s i)) ≠ 0) :
    ∃ c : ClosedFibreVertex22 → physicalEndFibre22 R W →+* K,
      (∀ i d, c i (q d) = χ i d) ∧
      ∃ read : (∀ i, ((c i).comp (physicalEndResidue22 R W)) ((j i).comp (s i)) = 1),
      ∀ i (a : Module.End R (P i)),
        originalCornerCharacter22 (j i) (s i) (split i)
          ((c i).comp (physicalEndResidue22 R W)) (read i) a = 0 →
        ∃ n : ℕ, a ^ (n+1) ∈ maximalIdeal R • (⊤ : Submodule R (Module.End R (P i))) := by
  classical
  let π := physicalEndResidue22 R W
  have sj (i : ClosedFibreVertex22) (x : P i) : s i (j i x) = x := DFunLike.congr_fun (split i) x
  have proj (i : ClosedFibreVertex22) : IsIdempotentElem ((j i).comp (s i)) := by
    change ((j i).comp (s i)) * ((j i).comp (s i)) = (j i).comp (s i)
    apply LinearMap.ext
    intro x
    exact congrArg (j i) (sj i (s i x))
  have idem (i : ClosedFibreVertex22) : IsIdempotentElem (q (e i)) := by
    rw [mark i]
    exact (proj i).map π
  have alive (i : ClosedFibreVertex22) : q (e i) ≠ 0 := fun h => live i ((mark i).symm.trans h)
  obtain ⟨c,hc⟩ := originalSixCharactersThroughEpi22 χ e label nil q onto idem alive
  have reads (l i : ClosedFibreVertex22) :
      c l (π ((j i).comp (s i))) = if i = l then 1 else 0 :=
    (congrArg (c l) (mark i).symm).trans ((hc l (e i)).trans (label l i))
  have read (i : ClosedFibreVertex22) : ((c i).comp π) ((j i).comp (s i)) = 1 :=
    (reads i i).trans (if_pos rfl)
  refine ⟨c, hc, read, ?_⟩
  intro i a ha
  let w := (j i).comp (a.comp (s i))
  have left : (j i).comp (s i) * w = w := by
    apply LinearMap.ext
    intro x
    exact congrArg (j i) (sj i (a (s i x)))
  have van (l : ClosedFibreVertex22) : c l (π w) = 0 := by
    by_cases h : i = l
    · subst l
      exact ha
    · have no := (reads l i).trans (if_neg h)
      calc
        c l (π w) = c l (π ((j i).comp (s i) * w)) :=
          congrArg (fun x => c l (π x)) left.symm
        _ = c l (π ((j i).comp (s i))) * c l (π w) := by rw [map_mul, map_mul]
        _ = 0 := by rw [no, zero_mul]
  obtain ⟨x,hx⟩ := onto (π w)
  have xn (l : ClosedFibreVertex22) : χ l x = 0 :=
    (hc l x).symm.trans ((congrArg (c l) hx).trans (van l))
  obtain ⟨n,hn⟩ := nil x xn
  have hn1 : x ^ (n+1) = 0 := by rw [pow_succ, hn, zero_mul]
  have red : π (w ^ (n+1)) = 0 := by
    rw [map_pow, ← hx, ← map_pow, hn1, map_zero]
  have hw : w ^ (n+1) ∈ physicalEndMax22 R W := Ideal.Quotient.eq_zero_iff_mem.mp red
  have hw' : w ^ (n+1) ∈ maximalIdeal R • (⊤ : Submodule R (Module.End R W)) := hw
  have hcomp := mapMaxEnd22 (cornerCompress22 (j i) (s i)) hw'
  refine ⟨n, ?_⟩
  rw [← cornerCompressPow22 (j i) (s i) (split i) a (n+1)]
  exact hcomp

#print axioms originalSixPhysicalCornerSmall22
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
end
