import HigherReconstruction.DiagonalSelectedTwOriginal

/-! Recovering the *intrinsic* embedding dimension, not the number
of variables in a distinguished formal chart. The quotient by any
equation of order at least two leaves the cotangent space unchanged.
The argument below uses the actual quotient map and identifies every
coordinate functional on the same maximal ideal modulo its square. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ClosedPoint
open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary DiagonalMixed
open IsLocalRing FormalSeriesPartial Split.Tangent
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 7600
set_option synthInstance.maxHeartbeats 180000

def ideal (k R : Type) [Field k] [CommRing R] [Algebra k R] [IsLocalRing R] :
    Submodule k R := (maximalIdeal R).restrictScalars k

def squares (k R : Type) [Field k] [CommRing R] [Algebra k R] [IsLocalRing R] :
    Submodule k (ideal k R) :=
  (((maximalIdeal R)^2).restrictScalars k).comap (ideal k R).subtype

abbrev Cot (k R : Type) [Field k] [CommRing R] [Algebra k R] [IsLocalRing R] :=
  (ideal k R) ⧸ (squares k R)

def dimension (k R : Type) [Field k] [CommRing R] [Algebra k R] [IsLocalRing R] : ℕ :=
  Module.finrank k (Cot k R)

variable {k R I : Type} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
    [Fintype I] {F : P k I} (s : Fibre k R F)
    (h : F ∈ maximalIdeal (P k I)^2)

omit [IsLocalRing R] [Fintype I] in
include h in
theorem evaluates (x : P k I) (i : I) :
    coeff (bump i) (s.onto (s.π x)).choose = coeff (bump i) x := by
  have z : (s.onto (s.π x)).choose - x ∈ Ideal.span {F} := by
    rw [← s.eq_zero,map_sub,(s.onto (s.π x)).choose_spec,sub_self]
  have a : Ideal.span {F} ≤ maximalIdeal (P k I)^2 := (Ideal.span_singleton_le_iff_mem _).mpr h
  have u := vanishes_linear (a z) i
  rwa [map_sub,sub_eq_zero] at u

def linearPart (h : F ∈ maximalIdeal (P k I)^2) : R →ₗ[k] (I → k) where
  toFun y i := coeff (bump i) (s.onto y).choose
  map_add' x y := by
    obtain ⟨a,rfl⟩ := s.onto x
    obtain ⟨b,rfl⟩ := s.onto y
    funext i
    rw [← map_add,Pi.add_apply,evaluates s h,evaluates s h,evaluates s h,map_add]
  map_smul' c x := by
    obtain ⟨a,rfl⟩ := s.onto x
    funext i
    rw [← map_smul,Pi.smul_apply,evaluates s h,evaluates s h,map_smul]
    rfl

omit [IsLocalRing R] [Fintype I] in
theorem linear_eval (x : P k I) (i : I) :
    linearPart s h (s.π x) i = coeff (bump i) x :=
  evaluates s h x i

omit [Fintype I] in
include h in
theorem closed (x : P k I) :
    s.π x ∈ maximalIdeal R ↔ constantCoeff x = 0 := by
  change ¬ IsUnit (s.π x) ↔ _
  rw [s.isUnit h,s.residue_eval h,not_ne_iff]

omit [Fintype I] in
theorem kills (y : R) (hy : y ∈ maximalIdeal R ^ 2) : linearPart s h y = 0 := by
  rw [sq] at hy
  refine Submodule.mul_induction_on (C:=fun z => linearPart s h z = 0) hy ?_ ?_
  · intro a ha b hb
    obtain ⟨x,rfl⟩ := s.onto a
    obtain ⟨z,rfl⟩ := s.onto b
    have q : x*z ∈ maximalIdeal (P k I)^2 := by
      rw [sq]
      exact Ideal.mul_mem_mul ((max_iff _).mpr ((closed s h _).mp ha))
        ((max_iff _).mpr ((closed s h _).mp hb))
    rw [← map_mul]
    exact funext fun i => (linear_eval s h _ i).trans (vanishes_linear q i)
  · intro a b ha hb
    rw [map_add,ha,hb,zero_add]

theorem reflects (y : R) (hy : y ∈ maximalIdeal R) (z : linearPart s h y = 0) :
    y ∈ maximalIdeal R ^ 2 := by
  obtain ⟨x,rfl⟩ := s.onto y
  obtain ⟨b,hb⟩ := exists_splitting _ ((closed s h _).mp hy)
  have b0 (j : I) : constantCoeff (b j) = 0 :=
    (first_coeff hb j).symm.trans ((linear_eval s h _ j).symm.trans (congrFun z j))
  rw [← hb,map_sum,sq]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_mul]
  exact Ideal.mul_mem_mul ((closed s h _).mpr (constantCoeff_X _)) ((closed s h _).mpr (b0 _))

def cotangent : Cot k R ≃ₗ[k] (I → k) := by
  let L := (linearPart s h).comp (ideal k R).subtype
  have onto : Function.Surjective L := by
    intro x
    refine ⟨⟨s.π (form x),(closed s h _).mpr (constant_zero (Split.Tangent.columns x))⟩,?_⟩
    exact funext fun i => (linear_eval s h _ i).trans (linear_part x i)
  have ker : squares k R = LinearMap.ker L :=
    Submodule.ext fun x => ⟨fun t => kills s h _ t,fun z => reflects s h _ x.property z⟩
  exact (Submodule.quotEquivOfEq _ _ ker).trans (L.quotKerEquivOfSurjective onto)

include s h in
theorem rank : dimension k R = Fintype.card I :=
  (cotangent s h).finrank_eq.trans (Module.finrank_pi k)

#print axioms evaluates
#print axioms kills
#print axioms reflects
#print axioms cotangent
#print axioms rank
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ClosedPoint
end

noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K.HExt.Polar BRTV BRTV.Hyperbolic
open Fibre.ClosedPoint
open PointRecovery.Morita HHPrimitive
variable {k I J R S : Type} [Field k] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (E : Equation k I R) (F : Equation k J S)
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 6600

include E in
omit [DecidableEq I] in
theorem embedding_dimension [IsLocalRing R] : dimension k R = Fintype.card I :=
  Fibre.ClosedPoint.rank (Fibre.ofEquiv E.coords) E.sing

theorem ring_balance {m n : ℕ} (w : rings E.F m ≃ₐ[k] rings F.F n) :
    Fintype.card I + 2*m = Fintype.card J + 2*n := by
  have d := iterate_sq E.sing m
  letI : IsLocalRing (rings E.F m) := Split.quotient_local _ d
  have x := Fibre.ClosedPoint.rank
    (Fibre.ofEquiv (AlgEquiv.refl : rings E.F m ≃ₐ[k] rings E.F m)) d
  have y := Fibre.ClosedPoint.rank (Fibre.ofEquiv w) (iterate_sq F.sing n)
  rw [extra_card] at x y
  exact x.symm.trans y

include E F in
omit [DecidableEq I] [DecidableEq J] in
theorem dimension_iff [IsLocalRing R] [IsLocalRing S] :
    dimension k R = dimension k S ↔ Fintype.card I = Fintype.card J := by
  rw [E.embedding_dimension,F.embedding_dimension]

variable [CharZero k] (M : Morse k)
theorem ring_levels {m n : ℕ} (p : E.OriginalProfile F M)
    (w : rings E.F m ≃ₐ[k] rings F.F n) :
    m = E.padLeft F M + min m n ∧ n = E.padRight F M + min m n := by
  obtain ⟨_,_,_,q⟩ :=
    (E.split M).profile_dimensions (F.split M) ((E.profile_iff F M).mp p)
  have cancellation (i j a b : ℕ)
      (c₁ : i + 2*(b-a) = j + 2*(a-b))
      (c₂ : i + 2*m = j + 2*n) :
      m = b-a + min m n ∧ n = a-b + min m n := by omega
  exact cancellation _ _ _ _ q (E.ring_balance F w)

/-- Matching the ambient dimensions at two *specified* levels gives
the necessary and sufficient extra condition for contact. -/
theorem contact_balance (roots : Block.RootCondition k) (p : E.OriginalProfile F M)
    (m n : ℕ) (bal : Fintype.card I + 2*m = Fintype.card J + 2*n) :
    Contact (iterate E.F m) (iterate F.F n) := by
  let a := E.split M
  let b := F.split M
  have prof := (E.profile_iff F M).mp p
  have odd := (a.parity_iff b).mp prof.2
  obtain ⟨u,_,_,_⟩ := a.profile_dimensions b prof
  have x := a.ambient_card
  have y := b.ambient_card
  rw [u,odd] at x
  have q (i j v w t : ℕ) (x₀ : i = 2*v+t) (y₀ : j = 2*w+t)
      (z : i + 2*m = j + 2*n) : v+m = w+n := by omega
  have count : Fintype.card (Split.Pairs (E.pairIndex M) m) =
      Fintype.card (Split.Pairs (F.pairIndex M) n) := by
    rw [Split.pairs_card,Split.pairs_card]
    exact q _ _ _ _ _ (by simpa only [Nat.add_assoc] using x)
      (by simpa only [Nat.add_assoc] using y) bal
  have sr := (a.iterate_h m).symm.trans (prof.1.trans (b.iterate_h n))
  have h := (a.iterate m).extend_contact (b.iterate n) roots
    ((a.iterate_o m).trans (odd.trans (b.iterate_o n).symm)) sr count
  rw [a.iterate_potential,b.iterate_potential] at h
  exact (E.contact_iterated_chart M m).trans (h.trans (F.contact_iterated_chart M n).symm)

#print axioms contact_balance
#print axioms embedding_dimension
#print axioms ring_balance
#print axioms dimension_iff
#print axioms ring_levels
end HigherReconstruction.ResidueDual.Node.Chart.Equation
end

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small ContactDescent.Small.Bridge Moser.AffineZariski
open PointRecovery.Morita BRTV
open HHPrimitive
open ContactDescent.Small.SelectedCells HHBarMap BarTriangular BarVariation BarCoderivation Characteristic.Unfold
open Characteristic.K.HExt.Unary.Monomial
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle
open Motion Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth
universe z
variable {k k₀ h l : Type} [Field k] [Field k₀] [Field h] [Field l]
  [CharZero k] [CharZero h] [CharZero l]
  {I I' : Type} [Fintype I] [DecidableEq I]
  [Fintype I'] [DecidableEq I']
variable {K : Type z} [Field K] [LinearOrder K]
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8500


open HHPrimitive.Anchor.Local (LHInput)
open ContactDescent.Small.SelectedCells.FiniteTw
open PointRecovery
open scoped Classical

variable {R R' : Type} [CommRing R] [CommRing R']
    [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']
    {Z : Singularity k R} {Z' : Singularity k R'}

open ResidueDual.Node.Chart (Equation Morse)

open BRTV.Hyperbolic BRTV.Fibre.ClosedPoint

/-- Exact levels, not just stable equivalence. The selected unmarked
supported equivalence and the two actual cotangent dimensions detect all
possible pairs (m,n) of stabilizations of the *unsplit* equations. The
statement concerns the existence of the comparisons; it does not claim
that a given equivalence realizes a prescribed ring map. -/
theorem intrinsic_conditions
    (E : Equation k I R) (F : Equation k I' R') (M : Morse k)
    (src : BRTVon Z) (src' : BRTVon Z')
    (s : SupportModel Z) (t : SupportModel Z')
    (roots : Block.RootCondition k) (geoBase : GeometricAt k) (kn : Hyperbolic.Periodicity k)
    (lh : LHInput k) (up : TransferAt k) (mixed : ShiftTransferAt k)
    (emb : Universal k h) (charts : GeometricAt h)
    (unit : COSmany h) (adj : COSat h) (perf : PerfectAt h) (modules : FreeModels h)
    (sq : (E.split M).o.isSome = true ∨ (F.split M).o.isSome = true → ∃ a : h, a*a = -1)
    (G : Hoch.Standard.{0,0} h)
    (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels (E.split M).residual) ((E.split M).normalized.ordered l))
    (ex : Kadeishvili.{0,0} h) (al : Crossing.{0,0} h)
    (cmp : Uniqueness.{0,0} h) (cos : Graph.COS41.{0,0} h)
    (dr : (E.split M).o.isSome = true → DRComponentInput h (E.split M).residual)
    (dr' : DR22 ((E.split M).normalized.ordered h) (fixedLabels (E.split M).residual) (width (E.split M).residual))
    (ch : ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k) :
    let c := Nonempty (OnPerfect Z'.supported Z.supported)
    (∀ m n : ℕ,
      (Nonempty (rings E.F m ≃ₐ[k] rings F.F n) ↔
        Contact (Hyperbolic.iterate E.F m) (Hyperbolic.iterate F.F n)) ∧
      (Nonempty (rings E.F m ≃ₐ[k] rings F.F n) ↔
        c ∧ dimension k R + 2*m = dimension k R' + 2*n) ∧
      (Nonempty (rings E.F m ≃ₐ[k] rings F.F n) ↔ c ∧
        m = E.padLeft F M + min m n ∧ n = E.padRight F M + min m n)) ∧
    (Nonempty (R ≃ₐ[k] R') ↔ Contact E.F F.F) ∧
    (Nonempty (R ≃ₐ[k] R') ↔ c ∧ dimension k R = dimension k R') := by
  have v := original_conditions E F M src src' s t roots geoBase kn lh up mixed
    emb charts unit adj perf modules sq G μ scalar cf ex al cmp cos dr dr' ch nul
  let b := Nonempty (OnPerfect Z'.supported Z.supported)
  have core (m n : ℕ) :
      Nonempty (rings E.F m ≃ₐ[k] rings F.F n) ↔
      b ∧ Fintype.card I + 2*m = Fintype.card I' + 2*n := by
    constructor
    · rintro ⟨q⟩
      have z : E.StableIsomorphism F := ⟨m,n,⟨q⟩⟩
      exact ⟨v.2.2.2.2.1.mp (v.2.2.2.1.mp z),E.ring_balance F q⟩
    · rintro ⟨p,eq⟩
      exact (E.contact_balance F M roots (v.1.mp p) m n eq).quotient
  have character (m n : ℕ) : Nonempty (rings E.F m ≃ₐ[k] rings F.F n) ↔
      Contact (Hyperbolic.iterate E.F m) (Hyperbolic.iterate F.F n) := by
    refine ⟨fun w => ?_,Contact.quotient⟩
    obtain ⟨p,eq⟩ := (core m n).mp w
    exact E.contact_balance F M roots (v.1.mp p) m n eq
  have raw : Nonempty (R ≃ₐ[k] R') ↔ Nonempty (rings E.F 0 ≃ₐ[k] rings F.F 0) := by
    constructor
    · rintro ⟨q⟩
      exact ⟨(E.coords.symm.trans q).trans F.coords⟩
    · rintro ⟨q⟩
      exact ⟨(E.coords.trans q).trans F.coords.symm⟩
  refine ⟨?_,raw.trans (character 0 0),raw.trans ?_⟩
  · intro m n
    refine ⟨character m n,?_,?_⟩
    · rw [E.embedding_dimension,F.embedding_dimension]
      exact core m n
    · constructor
      · rintro ⟨w⟩
        have z := ((core m n).mp ⟨w⟩).1
        exact ⟨z,E.ring_levels F M (v.1.mp z) w⟩
      · rintro ⟨z,p,q⟩
        have eq := (E.split M).profile_dimensions (F.split M)
          ((E.profile_iff F M).mp (v.1.mp z))
        have bal (i j l r u : ℕ) (t : i + 2*l = j + 2*r) (x : m = l+u)
            (y : n = r+u) : i + 2*m = j + 2*n := by omega
        exact (core m n).mpr ⟨z,bal _ _ _ _ _ eq.2.2.2 p q⟩
  · rw [E.embedding_dimension,F.embedding_dimension]
    simpa only [Nat.mul_zero,Nat.add_zero] using core 0 0

#print axioms intrinsic_conditions
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end



/-! The fixed Krull dimension conclusion needs no irreducibility.
An extra hyperbolic pair yields a surjection whose kernel contains a
non-zero-divisor. Pull any prime chain back along this surjection,
then insert a strict predecessor of its bottom term. -/
noncomputable section
namespace HigherReconstruction.PrimeGrowth.Hypersurface
variable {A B : Type} [CommRing A] [CommRing B]
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 200000

/-- An actual chain of n strict inclusions beginning at P. -/
inductive From (A : Type) [CommRing A] : Ideal A → ℕ → Prop where
  | point {P : Ideal A} : P.IsPrime → From A P 0
  | step {P Q : Ideal A} {n : ℕ} : P.IsPrime → P < Q → From A Q n → From A P (n+1)

def AtLeast (A : Type) [CommRing A] (n : ℕ) : Prop := ∃ P, From A P n

/-- Exact finite Krull dimension, expressed by its defining chain test. -/
def Dimension (A : Type) [CommRing A] (n : ℕ) : Prop :=
  AtLeast A n ∧ ¬ AtLeast A (n+1)

theorem From.prime {P : Ideal A} {n : ℕ} (t : From A P n) : P.IsPrime := by
  cases t with
  | point x => exact x
  | step x _ _ => exact x

theorem shorten {n : ℕ} (s : AtLeast A (n+1)) : AtLeast A n := by
  obtain ⟨p,h⟩ := s
  cases h with
  | step _ _ r => exact ⟨_,r⟩

theorem comap {n : ℕ} (f : A →+* B) (onto : Function.Surjective f)
    {p : Ideal B} (a : From B p n) : From A (p.comap f) n := by
  have strict : StrictMono (Ideal.comap f) := by
    intro i j h
    refine lt_of_le_not_ge (Ideal.comap_mono h.le) ?_
    intro le
    apply h.not_ge
    intro x hx
    obtain ⟨y,rfl⟩ := onto x
    exact le (show y ∈ Ideal.comap f j from hx)
  induction a with
  | point p => exact .point (p.comap f)
  | step p h _ ih => exact .step (p.comap f) (strict h) ih

theorem along {n : ℕ} (e : A ≃+* B) (s : AtLeast B n) : AtLeast A n := by
  obtain ⟨p,h⟩ := s
  exact ⟨_,comap e.toRingHom e.surjective h⟩

/-- In a possibly reducible ring, a regular element of a prime
ideal can be avoided by a strictly smaller prime. -/
theorem avoid (P : Ideal A) (hp : P.IsPrime) (x : A) (hx : x ∈ P)
    (reg : ∀ y : A, x*y = 0 → y = 0) : ∃ Q : Ideal A, Q.IsPrime ∧ Q < P := by
  let C : Submonoid A :=
    { carrier := {z | ∃ (n : ℕ) (y : A), y ∉ P ∧ x^n*y = z}
      one_mem' := ⟨0,1,hp.one_notMem,by rw [pow_zero,mul_one]⟩
      mul_mem' := by
        rintro _ _ ⟨m,y,hy,rfl⟩ ⟨n,z,hz,rfl⟩
        exact ⟨m+n,y*z,fun h => (hp.mem_or_mem h).elim hy hz,
          by rw [pow_add,mul_mul_mul_comm]⟩ }
  have kill (n : ℕ) (y : A) : x^n*y = 0 → y = 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact fun e => ih (reg _ e)
  have d : Disjoint (↑(⊥ : Ideal A) : Set A) C := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hz ⟨n,y,hy,rfl⟩
    exact hy ((kill n y (Ideal.mem_bot.mp hz)).symm ▸ P.zero_mem)
  obtain ⟨Q,hQ,_,dis⟩ := (⊥ : Ideal A).exists_le_prime_disjoint C d
  refine ⟨Q,hQ,lt_of_le_not_ge ?_ ?_⟩
  · intro y hy
    by_contra hy'
    exact Set.disjoint_left.mp dis hy ⟨0,y,hy',by rw [pow_zero,one_mul]⟩
  · intro sub
    exact Set.disjoint_left.mp dis (sub hx) ⟨1,1,hp.one_notMem,by rw [pow_one,mul_one]⟩

theorem grow {n : ℕ} (f : A →+* B) (onto : Function.Surjective f)
    (x : A) (hx : f x = 0) (reg : ∀ y : A, x*y = 0 → y = 0)
    (b : AtLeast B n) : AtLeast A (n+1) := by
  obtain ⟨p,hp⟩ := b
  have t := comap f onto hp
  have kx : x ∈ p.comap f := show f x ∈ p by rw [hx]; exact p.zero_mem
  obtain ⟨q,hq,lt⟩ := avoid _ t.prime x kx reg
  exact ⟨q,.step hq lt t⟩

theorem From.parts {P : Ideal A} {n : ℕ} (t : From A P (n+1)) :
    ∃ Q : Ideal A, P.IsPrime ∧ P < Q ∧ From A Q n := by
  cases t with
  | step a l t => exact ⟨_,a,l,t⟩

theorem three_chains : Dimension A 3 ↔ PrimeGrowth.Three A := by
  constructor
  · rintro ⟨⟨p,t⟩,hi⟩
    refine ⟨?_,?_⟩
    · obtain ⟨q,a,l,u⟩ := t.parts
      obtain ⟨r,b,m,v⟩ := u.parts
      obtain ⟨s,c,n,w⟩ := v.parts
      exact ⟨p,q,r,s,a,b,c,w.prime,l,m,n⟩
    · intro p q r s t hp hq hr hs ht l m n o
      exact hi ⟨p,.step hp l (.step hq m (.step hr n (.step hs o (.point ht))))⟩
  · rintro ⟨⟨p,q,r,s,hp,hq,hr,hs,l,m,n⟩,hi⟩
    refine ⟨⟨p,.step hp l (.step hq m (.step hr n (.point hs)))⟩,?_⟩
    rintro ⟨p₀,t⟩
    obtain ⟨q₀,a,l₀,u⟩ := t.parts
    obtain ⟨r₀,b,m₀,v⟩ := u.parts
    obtain ⟨s₀,c,n₀,w⟩ := v.parts
    obtain ⟨t₀,d,o,z⟩ := w.parts
    exact hi p₀ q₀ r₀ s₀ t₀ a b c d z.prime l₀ m₀ n₀ o

#print axioms three_chains
#print axioms comap
#print axioms avoid
#print axioms grow
end HigherReconstruction.PrimeGrowth.Hypersurface
end

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Hyperbolic
open MvPowerSeries FormalDiagonalHessian FormalCoordinateErasure
open PrimeGrowth.Hypersurface
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {F : P k I}
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 7500

/-- Killing the new pair is a retraction to the original equation. -/
def forget (F : P k I) : Hyp (add F) →+* Hyp F :=
  Ideal.Quotient.lift (Ideal.span {add F})
    ((Ideal.Quotient.mk (Ideal.span {F})).comp atZero.toRingHom) (by
      intro x hx
      obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
      change Ideal.Quotient.mk (Ideal.span {F}) (atZero (add F * y)) = 0
      rw [map_mul,atZero_add,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
      exact dvd_mul_right _ _)

theorem forget_surj : Function.Surjective (forget F) := by
  intro y
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨Ideal.Quotient.mk (Ideal.span {add F}) (incl z),?_⟩
  change Ideal.Quotient.mk (Ideal.span {F}) (atZero (incl z)) = _
  rw [atZero_incl]

def extraAxis (F : P k I) : Hyp (add F) :=
  Ideal.Quotient.mk (Ideal.span {add F}) (pair false)

theorem forget_axis : forget F (extraAxis F) = 0 := by
  change Ideal.Quotient.mk (Ideal.span {F}) (atZero (pair false)) = 0
  rw [atZero_pair,map_zero]

/-- Even for reducible F, the extra axis u cannot be a zero-divisor
modulo F+uv. Write uz=(F+uv)w and erase u: the image of F+uv is
nonzero since setting both u and v to zero recovers F. Hence w vanishes
modulo u, and one may cancel u in the ambient power-series domain. -/
theorem regular_axis (nzF : F ≠ 0) (y : Hyp (add F)) (h : extraAxis F * y = 0) :
    y = 0 := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [extraAxis,← map_mul,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] at h
  obtain ⟨w,eq⟩ := h
  let i : Plus I := .inr false
  let u : P k (Plus I) := pair false
  let e : P k (Plus I) →+* P k (Plus I) := erase {i}
  have ne : u ≠ 0 := by
    intro bad
    have g : coeff (Finsupp.single i 1) u = 1 := coeff_index_single_self_X i
    rw [bad,map_zero] at g
    exact zero_ne_one g
  have erased : e u = 0 := by
    change erase {i} (X i : P k (Plus I)) = _
    rw [erase_X,if_pos (Finset.mem_singleton_self _)]
  have survives : e (add F) ≠ 0 := by
    intro bad
    have r := erase_single_difference i (add F)
    change add F - e (add F) = u * _ at r
    rw [bad,sub_zero] at r
    have dz : atZero u = 0 := atZero_pair false
    have j := congrArg atZero r
    rw [atZero_add,map_mul,dz,zero_mul] at j
    exact nzF j
  change u*z = add F*w at eq
  have result := congrArg e eq
  rw [map_mul,erased,zero_mul,map_mul] at result
  have van := (mul_eq_zero.mp result.symm).resolve_left survives
  have r := erase_single_difference i w
  change w - e w = u * _ at r
  rw [van,sub_zero] at r
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  refine ⟨divideX i w,mul_left_cancel₀ ne ?_⟩
  calc
    u * z = add F * w := eq
    _ = add F * (u * divideX i w) := congrArg (add F * ·) r
    _ = u * (add F * divideX i w) := mul_left_comm _ _ _

theorem bigger (nzF : F ≠ 0) {d : ℕ} (e : AtLeast (Hyp F) d) :
    AtLeast (Hyp (add F)) (d+1) :=
  grow (forget F) forget_surj (extraAxis F) forget_axis (regular_axis nzF) e

theorem positive_levels (nzF : F ≠ 0) {d : ℕ} (e : AtLeast (Hyp F) d) (m : ℕ) :
    AtLeast (rings F m) d ∧ (0 < m → AtLeast (rings F m) (d+1)) := by
  induction m with
  | zero => exact ⟨e,fun h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    have t := bigger (iterate_nz nzF m) ih.1
    exact ⟨shorten t,fun _ => t⟩

#print axioms forget_surj
#print axioms forget_axis
#print axioms regular_axis
#print axioms positive_levels
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Hyperbolic
end

noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K.HExt.Polar BRTV BRTV.Hyperbolic
open PrimeGrowth.Hypersurface
variable {k I J R S : Type} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  (E : Equation k I R) (F : Equation k J S) (M : Morse k)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 7800

omit [DecidableEq I] [DecidableEq J] in
theorem cannot_grow {d : ℕ} (dE : Dimension R d) (dF : Dimension S d) {m n : ℕ}
    (w : rings E.F m ≃ₐ[k] rings F.F n) (z : n = 0) : m = 0 := by
  subst n
  by_contra hn
  have old := along E.coords.symm.toRingEquiv dE.1
  have ext := (positive_levels E.nz old m).2 (Nat.pos_of_ne_zero hn)
  exact dF.2 (along (F.coords.trans w.symm).toRingEquiv ext)

theorem equal_dimension {d : ℕ} (dE : Dimension R d) (dF : Dimension S d)
    (h : E.MinimalContact F M) :
    Fintype.card I = Fintype.card J ∧ Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] S) := by
  obtain ⟨x,y,r⟩ := h
  obtain ⟨q⟩ := r.quotient
  have zero : E.padLeft F M = 0 ∧ E.padRight F M = 0 := by
    by_cases z : E.padRight F M = 0
    · exact ⟨E.cannot_grow F dE dF q z,z⟩
    · have dz := y.mp (Nat.pos_of_ne_zero z)
      have a := Nat.eq_zero_of_not_pos fun w => (not_lt_of_ge dz.le) (x.mp w)
      exact ⟨a,F.cannot_grow E dF dE q.symm a⟩
  rw [zero.1,zero.2] at r
  have c : Contact E.F F.F := r
  obtain ⟨e⟩ := c.quotient
  exact ⟨Split.Tangent.size c,c,⟨(E.coords.trans e).trans F.coords.symm⟩⟩

#print axioms cannot_grow
#print axioms equal_dimension
end HigherReconstruction.ResidueDual.Node.Chart.Equation
end

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small ContactDescent.Small.Bridge Moser.AffineZariski
open PointRecovery.Morita BRTV
open HHPrimitive
open ContactDescent.Small.SelectedCells HHBarMap BarTriangular BarVariation BarCoderivation Characteristic.Unfold
open Characteristic.K.HExt.Unary.Monomial
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle
open Motion Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth
universe z
variable {k k₀ h l : Type} [Field k] [Field k₀] [Field h] [Field l]
  [CharZero k] [CharZero h] [CharZero l]
  {I I' : Type} [Fintype I] [DecidableEq I]
  [Fintype I'] [DecidableEq I']
variable {K : Type z} [Field K] [LinearOrder K]
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8500


open HHPrimitive.Anchor.Local (LHInput)
open ContactDescent.Small.SelectedCells.FiniteTw
open PointRecovery
open scoped Classical

variable {R R' : Type} [CommRing R] [CommRing R']
    [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']
    {Z : Singularity k R} {Z' : Singularity k R'}

open ResidueDual.Node.Chart (Equation Morse)

open PrimeGrowth.Hypersurface

/-- The directed reconstruction application avoids every reverse
comparison: no geometric support test, no periodicity, no common
model on the stabilized base rings. -/
theorem supported_original
    (E : Equation k I R) (F : Equation k I' R') (M : Morse k)
    (src : BRTVon Z) (src' : BRTVon Z')
    (roots : Block.RootCondition k) (p : OnPerfect Z'.supported Z.supported)
    (lh : LHInput k) (up : TransferAt k) (mixed : ShiftTransferAt k)
    (emb : Universal k h) (charts : GeometricAt h)
    (unit : COSmany h) (adj : COSat h) (perf : PerfectAt h) (modules : FreeModels h)
    (sq : (E.split M).o.isSome = true ∨ (F.split M).o.isSome = true → ∃ a : h, a*a = -1)
    (G : Hoch.Standard.{0,0} h)
    (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels (E.split M).residual) ((E.split M).normalized.ordered l))
    (ex : Kadeishvili.{0,0} h) (al : Crossing.{0,0} h)
    (cmp : Uniqueness.{0,0} h) (cos : Graph.COS41.{0,0} h)
    (dr : (E.split M).o.isSome = true → DRComponentInput h (E.split M).residual)
    (dr' : DR22 ((E.split M).normalized.ordered h) (fixedLabels (E.split M).residual) (width (E.split M).residual))
    (ch : ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k) :
    E.OriginalProfile F M ∧ E.MinimalContact F M ∧
    (∀ d : ℕ, Dimension R d → Dimension R' d →
       Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] R')) ∧
    (PrimeGrowth.Three R → PrimeGrowth.Three R' →
       Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] R')) := by
  let a := E.split M
  let b := F.split M
  obtain ⟨_,par,c⟩ := a.regular_to_contact b (E.chart M) (F.chart M)
    src src' (E.split_nz M) (F.split_nz M) p lh up mixed emb charts unit adj perf
    modules sq G μ scalar cf ex al cmp cos dr dr' ch nul
  have read := (E.profile_iff F M).mpr ⟨c,(a.parity_iff b).mpr par⟩
  have small := E.exact_minimal F M roots read
  have app (d : ℕ) (x : Dimension R d) (y : Dimension R' d) :=
    (E.equal_dimension F M x y small).2
  exact ⟨read,small,app,fun x y => app 3 (three_chains.mpr x) (three_chains.mpr y)⟩

#print axioms supported_original

/-- The fixed dimension consequence on the two unsplit hypersurfaces.
The input uses actual prime chains of the two presented rings. Neither
the ambient dimensions nor the ring domains are extra assumptions. -/
theorem fixed_krull
    (E : Equation k I R) (F : Equation k I' R') (M : Morse k)
    (src : BRTVon Z) (src' : BRTVon Z')
    (s : SupportModel Z) (t : SupportModel Z')
    (roots : Block.RootCondition k) (geoBase : GeometricAt k) (kn : Hyperbolic.Periodicity k)
    (lh : LHInput k) (up : TransferAt k) (mixed : ShiftTransferAt k)
    (emb : Universal k h) (charts : GeometricAt h)
    (unit : COSmany h) (adj : COSat h) (perf : PerfectAt h) (modules : FreeModels h)
    (sq : (E.split M).o.isSome = true ∨ (F.split M).o.isSome = true → ∃ a : h, a*a = -1)
    (G : Hoch.Standard.{0,0} h)
    (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels (E.split M).residual) ((E.split M).normalized.ordered l))
    (ex : Kadeishvili.{0,0} h) (al : Crossing.{0,0} h)
    (cmp : Uniqueness.{0,0} h) (cos : Graph.COS41.{0,0} h)
    (dr : (E.split M).o.isSome = true → DRComponentInput h (E.split M).residual)
    (dr' : DR22 ((E.split M).normalized.ordered h) (fixedLabels (E.split M).residual) (width (E.split M).residual))
    (ch : ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k) :
    ∀ d : ℕ, Dimension R d → Dimension R' d →
      let c := Nonempty (OnPerfect Z'.supported Z.supported)
      let f := Nonempty (OnPerfect Z'.model Z.model)
      let a := Nonempty (R ≃ₐ[k] R')
      (c ↔ a) ∧ (f ↔ a) ∧ (E.StableIsomorphism F ↔ a) ∧
      (Contact E.F F.F ↔ a) ∧ (c → Fintype.card I = Fintype.card I') := by
  intro d a b
  have v := original_conditions E F M src src' s t roots geoBase kn lh up mixed
    emb charts unit adj perf modules sq G μ scalar cf ex al cmp cos dr dr' ch nul
  have core := v.1.trans (v.2.1.trans v.2.2.1)
  have back : Nonempty (R ≃ₐ[k] R') → E.StableIsomorphism F := by
    rintro ⟨q⟩
    exact ⟨0,0,⟨(E.coords.symm.trans q).trans F.coords⟩⟩
  have forward (w : E.StableIsomorphism F) :=
    E.equal_dimension F M a b (v.2.2.2.2.2.1 w)
  have iso : E.StableIsomorphism F ↔ Nonempty (R ≃ₐ[k] R') :=
    ⟨fun w => (forward w).2.2,back⟩
  refine ⟨core.trans iso,v.2.2.2.1.symm.trans iso,iso,
    ⟨?_,fun w => (forward (back w)).2.1⟩,fun x => (forward (core.mp x)).1⟩
  intro z
  obtain ⟨q⟩ := z.quotient
  exact ⟨(E.coords.trans q).trans F.coords.symm⟩

#print axioms fixed_krull
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end

