import HigherReconstruction.DiagonalSelectedTwIntrinsic
import HigherReconstruction.DiagonalSelectedTwRightApplication

/-! The minimum padding lies on the lower-dimensional side. For
arbitrary prime chains we obtain a strict-growth assertion. At any
finite intrinsic dimensions this is exactly the printed inequality. -/
noncomputable section
namespace HigherReconstruction.PrimeGrowth.Hypersurface
variable {A B : Type} [CommRing A] [CommRing B] {d e i : ℕ}

theorem truncate (p : AtLeast A d) (h : i ≤ d) : AtLeast A i := by
  induction d with
  | zero =>
    obtain rfl : i=0 := by omega
    exact p
  | succ d ih =>
    rcases h.eq_or_lt with e|l
    · subst i
      exact p
    · exact ih (shorten p) (by omega)

theorem bounded (p : Dimension A d) (t : AtLeast A i) : i ≤ d := by
  by_contra h
  exact p.2 (truncate t (by omega))

def Below (A B : Type) [CommRing A] [CommRing B] : Prop :=
  ∀ i, AtLeast A i → AtLeast B (i+1)

theorem below_iff (x : Dimension A d) (y : Dimension B e) : Below A B ↔ d<e :=
  ⟨fun h => bounded y (h d x.1),fun h _ w => truncate y.1 (by have := bounded x w; omega)⟩

#print axioms truncate
#print axioms bounded
#print axioms below_iff
end HigherReconstruction.PrimeGrowth.Hypersurface

namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K.HExt.Polar BRTV BRTV.Hyperbolic
open PrimeGrowth.Hypersurface
variable {k I J R S : Type} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  (E : Equation k I R) (F : Equation k J S) (M : Morse k)
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 7600

def LowerOnly : Prop :=
  ∃ m n : ℕ, (m=0 ∨ n=0) ∧ (0<m → Below R S) ∧ (0<n → Below S R) ∧
    Nonempty (rings E.F m ≃ₐ[k] rings F.F n)

def AtDimensions (d e : ℕ) : Prop :=
  ∃ m n : ℕ, (0<m ↔ d<e) ∧ (0<n ↔ e<d) ∧ Nonempty (rings E.F m ≃ₐ[k] rings F.F n)

omit [DecidableEq I] [DecidableEq J] in
theorem growth {m n : ℕ} (w : rings E.F m ≃ₐ[k] rings F.F n)
    (z : n=0) (p : 0<m) : Below R S := by
  subst n
  intro d t
  have old := along E.coords.symm.toRingEquiv t
  have step := (positive_levels E.nz old m).2 p
  exact along (F.coords.trans w.symm).toRingEquiv step

theorem lower (h : E.MinimalContact F M) : E.LowerOnly F := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨w⟩ := c.quotient
  have q : E.padLeft F M = 0 ∨ E.padRight F M = 0 := by omega
  exact ⟨E.padLeft F M,E.padRight F M,q,fun p => E.growth F w (by omega) p,
    fun p => F.growth E w.symm (by omega) p,⟨w⟩⟩

omit [DecidableEq I] [DecidableEq J] in
theorem lower_stable : E.LowerOnly F → E.StableIsomorphism F :=
  fun ⟨m,n,_,_,_,w⟩ => ⟨m,n,w⟩

omit [DecidableEq I] [DecidableEq J] in
theorem at_dimensions {d e : ℕ} (x : Dimension R d) (y : Dimension S e) :
    E.LowerOnly F ↔ E.AtDimensions F d e := by
  have z (w : rings E.F 0 ≃ₐ[k] rings F.F 0) : d=e := by
    let u : R ≃ₐ[k] S := (E.coords.trans w).trans F.coords.symm
    exact le_antisymm (bounded y (along u.symm.toRingEquiv x.1))
      (bounded x (along u.toRingEquiv y.1))
  constructor
  · rintro ⟨m,n,_,g,j,⟨w⟩⟩
    have a := fun p => (below_iff x y).mp (g p)
    have b := fun p => (below_iff y x).mp (j p)
    have t : m=0 → n=0 → d=e := by
      intro l r
      subst m n
      exact z w
    exact ⟨m,n,by omega,by omega,⟨w⟩⟩
  · rintro ⟨m,n,a,b,w⟩
    exact ⟨m,n,by omega,fun p => (below_iff x y).mpr (a.mp p),
      fun p => (below_iff y x).mpr (b.mp p),w⟩

#print axioms growth
#print axioms lower
#print axioms lower_stable
#print axioms at_dimensions
end HigherReconstruction.ResidueDual.Node.Chart.Equation
end

/-! Every direction at the original equations. The padding in (iii)
can be positive only on the strictly smaller side in the prime order. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small
open PointRecovery PointRecovery.Morita BRTV
open HHPrimitive
open ResidueDual.Node.Chart (Equation Morse)
open PrimeGrowth.Hypersurface
open scoped Classical
universe z
variable {k h l : Type} [Field k] [Field h] [Field l]
  [CharZero k] [CharZero h] [CharZero l] [Uncountable h]
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type z} [Field K] [LinearOrder K]
  {R S : Type} [CommRing R] [CommRing S]
  [_root_.Algebra k R] [_root_.Algebra k S] [IsLocalRing R] [IsLocalRing S]
  {Z : Singularity k R} {W : Singularity k S}
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 9900


variable (E : Equation k I R) (F : Equation k J S) (M : Morse k)
    (src : BRTVon Z) (tgt : BRTVon W) (roots : Block.RootCondition k)
    (d : Data E F M Z h l K)


include src tgt d roots in
theorem printed (base : FreeModels k) (geo : GeometricAt k)
    (kn : Hyperbolic.Periodicity k) (s : Representatives Z) (t : Representatives W) :
    let c₁ := Nonempty (OnPerfect W.supported Z.supported)
    let c₂ := E.OriginalProfile F M
    let c₃ := E.LowerOnly F
    let c₄ := Nonempty (OnPerfect W.model Z.model)
    (c₁ → c₂) ∧ (c₂ → c₃) ∧ (c₃ → c₁) ∧ (c₃ → c₄) ∧ (c₄ → c₁) := by
  obtain ⟨a⟩ := src _ E.nz E.sing E.coords
  obtain ⟨b⟩ := tgt _ F.nz F.sing F.coords
  exact ⟨fun p => original E F M src tgt d p.some,
    fun q => E.lower F M (E.exact_minimal F M roots q),
    fun x => stable_supported E F base geo src tgt (E.lower_stable F x),
    fun x => stable_full E F geo kn a b (E.lower_stable F x),
    fun p => full_supported a b E.nz E.sing F.nz F.sing s t p.some⟩

include src tgt d roots in
theorem printed_at (base : FreeModels k) (geo : GeometricAt k)
    (kn : Hyperbolic.Periodicity k) (s : Representatives Z) (t : Representatives W)
    {m n : ℕ} (l' : Dimension R m) (r' : Dimension S n) :
    let c₁ := Nonempty (OnPerfect W.supported Z.supported)
    let c₂ := E.OriginalProfile F M
    let c₃ := E.AtDimensions F m n
    let c₄ := Nonempty (OnPerfect W.model Z.model)
    (c₁ ↔ c₂) ∧ (c₂ ↔ c₃) ∧ (c₃ ↔ c₄) ∧ (c₄ ↔ c₁) ∧
      (c₁ → E.MinimalContact F M) ∧
      (m=n → (c₁ ↔ Nonempty (R ≃ₐ[k] S)) ∧ (c₄ ↔ Contact E.F F.F)) := by
  obtain ⟨a,b,c,j,r⟩ := printed E F M src tgt roots d base geo kn s t
  have w := E.at_dimensions F l' r'
  have back : Nonempty (R ≃ₐ[k] S) → Nonempty (OnPerfect W.supported Z.supported) := by
    rintro ⟨e⟩
    exact c ⟨0,0,Or.inl rfl,by intro h; omega,by intro h; omega,
      ⟨(E.coords.symm.trans e).trans F.coords⟩⟩
  have h := fun z => E.exact_minimal F M roots (a z)
  refine ⟨⟨a,fun z => c (b z)⟩,⟨fun z => w.mp (b z),fun z => a (c (w.mpr z))⟩,
    ⟨fun z => j (w.mpr z),fun z => w.mp (b (a (r z)))⟩,
    ⟨r,fun z => j (b (a z))⟩,h,?_⟩
  intro eq
  subst n
  have fixed := fun z => E.equal_dimension F M l' r' (h z)
  refine ⟨⟨fun z => (fixed z).2.2,back⟩,⟨fun z => (fixed (r z)).2.1,?_⟩⟩
  intro y
  exact j ⟨0,0,Or.inl rfl,by intro g; omega,by intro g; omega,y.quotient⟩

#print axioms printed
#print axioms printed_at
end HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small
end

