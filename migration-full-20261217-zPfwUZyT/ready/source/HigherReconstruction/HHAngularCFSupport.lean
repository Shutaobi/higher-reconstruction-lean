import HigherReconstruction.HHAngularCFInvariant
/-! Reduction on the geometric pure-cubic sector. Every nonzero
packet there hits each ground slot and no aerial slot. Consequently
the fixed output arity bounds the number of aerial vertices already
at the level of actual top graphs. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration
namespace Cubic
variable {G : Graph b m} {c : Colour b m I} {j : Fin (b+1) → Key I}

def Large (j : Fin (b+1) → Key I) : Prop :=
  ∀ i,(j i).s = ∅ ∧ 3 ≤ (j i).e.degree

structure Eligible (G : Graph b m) : Prop where
  higher : 1 ≤ b
  target : ∀ e,∃ t,G.dst e = .inr t
  hit : ∀ t, ∃ e,G.dst e = .inr t
  val : ∀ i,3 ≤ G.valence i

theorem Eligible.bound (a : Eligible G) : b+3 ≤ m := by
  have h := Finset.sum_le_sum (s:=univ) (fun i _ => a.val i)
  rw [Graph.total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  omega

theorem large_iff : Large j ↔ Program.Cubic (List.ofFn j) := by
  constructor
  · intro h t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact h i
  intro h i
  exact h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem exterior (h : Large j) (v : binds G c (profile j)) (e : Slot b m) :
    ∃ i,c e = some i := by
  cases u : c e with
  | some i => exact ⟨i,rfl⟩
  | none =>
    have eq := (v (G.src e)).2
    simp [profile,(h (G.src e)).1,Weight.eta] at eq
    have he : e ∈ fibre G c (G.src e) none := by simp [fibre,outgoing,u]
    rw [eq] at he
    exact False.elim (notMem_empty _ he)

theorem unit_coefficient (o : Weight.Labels I) (h : Large j) (i : Fin (b+1)) :
    aerialInput o k (j i) = period k (j i).r • (1 : Exterior k I) := by
  simp [aerialInput,(h i).1,Weight.eta,letters,Unary.wedge]

theorem aerial_zero (P : Palette k I) (o : Weight.Labels I) (h : Large j)
    (v : binds G c (profile j)) (t : Fin (b+1)) (l : List (Slot b m)) (hl : l ≠ []) :
    Laurent.incoming P (aerialInput o k (j t)) (l.map fun e => (flag (c e)).hit k) = 0 := by
  rw [unit_coefficient o h t]
  cases l with
  | nil => exact (hl rfl).elim
  | cons e l =>
    obtain ⟨i,ui⟩ := exterior h v e
    rw [List.map_cons,ui]
    change Laurent.incoming P (D k i (period k (j t).r • 1)) _ = _
    have z : D k i (period k (j t).r • 1) = 0 :=
      ((Graph.diff k i).map_smul (period k (j t).r) 1).trans
        (by rw [Graph.diff_one,smul_zero])
    rw [z,incoming_zero]

theorem nonzero {o : Weight.Labels I} [LinearOrder K] (hb : 1 ≤ b)
    (s : Top b m) (w : Fin m → E P) (μ : Measure K k b m)
    (h : Large j) (v : binds (frame s) c (profile j))
    (hz : contribution P o j w μ s c ≠ 0) : Eligible (frame s) where
  higher := hb
  target e := by
    cases a : (frame s).dst e with
    | inr t => exact ⟨t,rfl⟩
    | inl t =>
      exfalso
      apply hz
      dsimp only [contribution]
      have ne : arrival (frame s) (.inl t) ≠ [] :=
        List.ne_nil_of_mem (a:=e) (by simp [arrival,a,slots_total])
      have H : Laurent.wedge P
          (fun u => (arrival (frame s) u).map fun f => (flag (c f)).hit k)
          (vertices b m) (sample o j w) = 0 := by
        apply List.prod_eq_zero
        exact List.mem_map.mpr ⟨.inl t, List.mem_toFinset.mp (by
          rw [vertices_complete]; exact mem_univ _),aerial_zero P o h v t _ ne⟩
      rw [H,smul_zero]
  hit t := by
    by_contra e
    apply hz
    dsimp only [contribution]
    rw [μ.weight_zero (frame s) t (not_exists.mp e),zero_mul,zero_smul]
  val i := by
    have q := ((binding P o (frame s) c (profile j) j).mpr v).valence i
    change ((frame s).valence i : ℤ) = Geometry.order (j i) at q
    simp only [Geometry.order,Weight.arity,(h i).1,Weight.eta,notMem_empty,if_false,add_zero] at q
    have e := (h i).2
    omega

abbrev Admissible (m : ℕ) :=
  Σ i : Fin (m+1), {s : Top i.val m // Eligible (frame s)}

def present {s : Top b m} (e : Eligible (frame s)) : Admissible m :=
  ⟨⟨b,by have := e.bound;omega⟩,s,e⟩

theorem supported [LinearOrder K] (o : Weight.Labels I) (hb : 1 ≤ b) (w : Fin m → E P)
    (μ : Measure K k b m) (h : Large j) :
    integral P o j w μ =
      ∑ t ∈ (univ : Finset (Index (profile j) m)).filter
        (fun t => Eligible (frame t.val.1)),contribution P o j w μ t.val.1 t.val.2 := by
  symm
  apply sum_subset (filter_subset _ _)
  intro t ht ne
  by_contra a
  exact ne (mem_filter.mpr ⟨ht,nonzero hb t.val.1 w μ h t.property a⟩)

#print axioms Eligible.bound
#print axioms large_iff
#print axioms exterior
#print axioms aerial_zero
#print axioms nonzero
#print axioms supported
end Cubic
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
