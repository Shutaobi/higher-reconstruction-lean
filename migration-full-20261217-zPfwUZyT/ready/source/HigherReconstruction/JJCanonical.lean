import HigherReconstruction.JJFactors

/-!
# §7.4 marked uniqueness of the two-vertex augmentation
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks
open FiniteQuotient FiniteQuotient.Standard IsLocalRing
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 85000
variable {R M : Type} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
local notation "Λ" => Module.End R (R × M)
local notation "𝔪" => maximalIdeal R
local notation "ϵ" => ((1:R),(0:M))

open FiniteQuotient.Recognition PCDual.GZ.AdicRadical
local notation "a₀" => oneBlock R M
local notation "e₀" => endMark (N:=fun _ : Unit => M) a₀
variable {k : Type} [Field k] [Algebra k R] [Module k M] [IsScalarTower k R M]
  (nf : IsEmpty (Corner R M)) (hres : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
  (p : Character k ((C R M).A k))

local notation "Aug" => EndAugmented (k:=k) (N:=fun _ : Unit => M) a₀

theorem expansion (v : Option Unit → k) : v =
    v none • Pi.single none 1 + v (some ()) • Pi.single (some ()) 1 := by
  funext i;cases i <;> simp

theorem vertices (D : Aug) (i : Option Unit) : D.i (Pi.single i 1) = e₀ i := by
  rw [←D.vertex i]
  exact congrArg (fun d : DecidableEq (Option Unit) =>
    D.i (@Pi.single (Option Unit) (fun _ => k) (fun _ => inferInstance) d i 1))
    (Subsingleton.elim _ _)

theorem split_read (D : Aug) (v : Option Unit → k) : pair nf hres p (D.i v) = v := by
  conv => lhs; rw [expansion v]
  rw [map_add,map_smul,map_smul,vertices,vertices,map_add,map_smul,map_smul,pair_mark,pair_mark]
  exact (expansion v).symm

/-- Any augmentation on these two fixed projectors with Jacobson kernel is
the actual free/stable character pair. No unconstrained change of labels. -/
theorem exact_read (D : Aug) : D.π = pair nf hres p := by
  ext x i
  have rad : x-D.i (D.π x) ∈ radical Λ := by
    rw [←D.kernel,RingHom.mem_ker]
    change D.π (x-D.i (D.π x)) = 0
    rw [map_sub,D.section_law _,sub_self]
  have h := radical_killed (pair nf hres p) rad
  rw [map_sub,split_read,sub_eq_zero] at h
  exact congrFun h.symm i

include nf hres p in
theorem unique (D D' : Aug) : D = D' := by
  have e : D.π = D'.π := (exact_read nf hres p D).trans (exact_read nf hres p D').symm
  have i : D.i = D'.i := by
    apply AlgHom.ext;intro v
    rw [expansion v,map_add,map_smul,map_smul,vertices,vertices,
      map_add,map_smul,map_smul,vertices,vertices]
  cases D; cases D';cases i;cases e;rfl

#print axioms expansion
#print axioms split_read
#print axioms exact_read
#print axioms unique
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Blocks

