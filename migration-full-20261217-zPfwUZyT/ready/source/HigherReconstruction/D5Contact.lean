import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The two D₅ contact obstructions (label `d5:nonmember`)

The calculation uses arbitrary coefficient functions on the monomials
`t^i Y^j Z^k X^l` over any characteristic-zero commutative ring. No finite
rank or nonmembership result is an input. A dual polynomial annihilates
all multiples of each extended contact generator, not just multiples of
bounded or prescribed degree. Weights are applied *after* differentiation.
-/

namespace HigherReconstruction.D5Contact

structure Ix where
  t : ℕ
  y : ℕ
  z : ℕ
  x : ℕ
  deriving DecidableEq, Repr

def weight (i : Ix) := i.t + 4*i.y + 6*i.z + 8*i.x

def origin : Ix := ⟨0,0,0,0⟩

def divides (d e : Ix) : Bool :=
  d.x ≤ e.x && d.z ≤ e.z && d.y ≤ e.y && d.t ≤ e.t

def minus (e d : Ix) : Ix := ⟨e.t - d.t, e.y - d.y, e.z - d.z, e.x - d.x⟩

def plus (e d : Ix) : Ix := ⟨e.t + d.t, e.y + d.y, e.z + d.z, e.x + d.x⟩

abbrev Term := Ix × ℤ
abbrev Poly := List Term
abbrev Series (R : Type*) := Ix → R

variable {R : Type*} [CommRing R]

/-- A sparse list can also act as a linear functional on a series. -/
def pair : Poly → Series R → R
  | [], _ => 0
  | (i,a) :: rest, c => (a : R) * c i + pair rest c

/-- Coefficientwise multiplication by a polynomial, with no support restriction on `c`. -/
def times : Poly → Series R → Series R
  | [], _, _ => 0
  | (i,a) :: p, c, e =>
      (if divides i e then (a : R) * c (minus e i) else 0) + times p c e

def unitSeries : Series R := fun e => if e = origin then 1 else 0

def coeff (p : Poly) : Series R := times p unitSeries

/-- Insert or combine like terms, without assuming a sorted input. -/
def insert (i : Ix) (a : ℤ) : Poly → Poly
  | [] => [(i,a)]
  | (j,b) :: p => if i = j then (i,a+b) :: p else (j,b) :: insert i a p

theorem pair_insert (i : Ix) (a : ℤ) (p : Poly) (c : Series R) :
    pair (insert i a p) c = (a : R) * c i + pair p c := by
  induction p with
  | nil => simp [pair, insert]
  | cons q p ih =>
    rcases q with ⟨j,b⟩
    by_cases h : i = j
    · subst j; simp [pair, insert, add_mul, add_assoc]
    · simp [pair, insert, h, ih, add_left_comm]

/-- Transpose of polynomial multiplication at a single output coefficient.
The accumulator merges repeated input coefficients exactly over ℤ. -/
def pullOne (e : Ix) (b : ℤ) : Poly → Poly → Poly
  | [], acc => acc
  | (i,a) :: p, acc =>
      if divides i e then insert (minus e i) (b*a) (pullOne e b p acc)
      else pullOne e b p acc

theorem pair_pullOne (e : Ix) (b : ℤ) (p acc : Poly) (c : Series R) :
    pair (pullOne e b p acc) c = (b : R) * times p c e + pair acc c := by
  induction p with
  | nil => simp [pullOne, times]
  | cons q p ih =>
    rcases q with ⟨i,a⟩
    cases h : divides i e <;>
      simp [times, pullOne, h, pair_insert, ih, mul_add, mul_assoc, add_assoc]

def pull (p : Poly) : Poly → Poly
  | [] => []
  | (i,b) :: u => pullOne i b p (pull p u)

theorem pair_pull (p u : Poly) (c : Series R) :
    pair (pull p u) c = pair u (times p c) := by
  induction u with
  | nil => rfl
  | cons q u ih =>
    rcases q with ⟨i,b⟩
    simp [pull, pair_pullOne, ih, pair]

def zeroTest (u : Poly) : Bool := u.all (fun q => q.2 == 0)

theorem pair_zeroTest {p u : Poly} (h : zeroTest (pull p u) = true) (c : Series R) :
    pair u (times p c) = 0 := by
  rw [← pair_pull]
  generalize pull p u = v at h ⊢
  induction v with
  | nil => rfl
  | cons q v ih =>
    rcases q with ⟨i,b⟩
    simp [zeroTest] at h
    rw [pair, h.1, ih (by simpa [zeroTest] using h.2)]
    simp


/-! ## Equations from the arc, in common-denominator coordinates

Put N = 3 · 12⁵. In the dual-number ring, bᵢ = N xᵢ and
vᵢ = ∏_{j ≠ i} bⱼ / t. Thus bᵢ + εvᵢ corresponds to
N ξᵢ(N³ ε). Multiplying the hypersurface by N⁸ gives integer
coefficients throughout. The ε-term of the result is N¹¹ δ.
The rows below are in ascending order, with all high coefficients retained. -/

abbrev Row := List ℤ

def rowAdd : Row → Row → Row
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a+b) :: rowAdd as bs

def rowScale (c : ℤ) (a : Row) : Row := a.map (c * ·)

def rowMul : Row → Row → Row
  | [], _ => []
  | a :: as, b => rowAdd (rowScale a b) (0 :: rowMul as b)

abbrev Dual := Row × Row

def dAdd (a b : Dual) : Dual := (rowAdd a.1 b.1, rowAdd a.2 b.2)

def dMul (a b : Dual) : Dual :=
  (rowMul a.1 b.1, rowAdd (rowMul a.2 b.1) (rowMul a.1 b.2))

def dOne : Dual := ([1], [])

def N : ℤ := 3 * 12^5

def arc (a : ℤ) : Row :=
  [0, 0, N*a, 8*N / a, -36*N / a^3, 1000*N / (3*a^5)]

def v (a b c d : Row) : Row :=
  (rowMul (rowMul a b) (rowMul c d)).tail

def cartan : List Dual :=
  let a := arc 1
  let b := arc (-1)
  let c := arc 2
  let d := arc 3
  let e := arc 4
  [(a, v b c d e), (b, v a c d e), (c, v a b d e),
   (d, v a b c e), (e, v a b c d)]

/-- Ascending elementary symmetric functions of the squares of the roots:
multiplication by 1 + b² u on the generating polynomial. -/
def elem : List Dual → List Dual
  | [] => [dOne]
  | b :: bs =>
    let p := elem bs
    let term := dMul b b
    List.zipWith dAdd (p ++ [([],[])]) (([],[]) :: p.map (dMul term))

def terms (a : ℤ) (y z : ℕ) (p : Row) : Poly :=
  p.zipIdx.filterMap fun (c,i) =>
    if a*c = 0 then none else some (⟨i,y,z,0⟩, a*c)

/-- G = Y⁴ − e₁ Y³ + e₂ Y² − e₃ Y + e₄, and the linear term 2PZ. -/
def surface (part : Dual → Row) : Poly :=
  terms (2*N^3) 0 1 (part (cartan.foldr dMul dOne)) ++
  ((elem cartan).take 5).zipIdx.flatMap fun (a,j) =>
    terms ((-1)^j * N^(8-2*j)) (4-j) 0 (part a)

def equation : Poly :=
  [(⟨0,0,0,2⟩,N^8),(⟨0,1,2,0⟩,N^8)] ++ surface Prod.fst

def delta : Poly := surface Prod.snd

def homogeneous (j : ℕ) (p : Poly) : Poly := p.filter (fun q => weight q.1 == j)

def initial := homogeneous 16 equation

def nextPart := homogeneous 17 equation

def dt : Ix := ⟨1,0,0,0⟩
def dy : Ix := ⟨0,1,0,0⟩
def dz : Ix := ⟨0,0,1,0⟩
def dx : Ix := ⟨0,0,0,1⟩

def partialD (d : Ix) (p : Poly) : Poly :=
  p.filterMap fun (i,a) =>
    if divides d i then
      some (minus i d, a * ((d.t*i.t + d.y*i.y + d.z*i.z + d.x*i.x : ℕ) : ℤ))
    else none

/-- Integral multiples of the two separating dual vectors in
`computations/d5_contact_certificate.json`. The original ranks are not used. -/
def sepH1 : Poly := [
  (⟨1,4,0,0⟩, 9393),
  (⟨5,0,2,0⟩, 459),
  (⟨5,3,0,0⟩, 606),
  (⟨9,2,0,0⟩, 31)
]
def sepDelta : Poly := [
  (⟨0,0,2,0⟩, 621229160152993438900572323103195525351776141875),
  (⟨1,0,2,0⟩, -123572708682626743917071703545149537903173693036),
  (⟨0,2,1,0⟩, 116533426136493812870952714234987607804084224),
  (⟨2,0,2,0⟩, 29027683233825625636173136584788350281818557248),
  (⟨1,2,1,0⟩, 885693918412151585847464361780837082057408512),
  (⟨3,0,2,0⟩, 9318546926860659983702734316260720662412190208),
  (⟨3,3,0,0⟩, -1716666421982084189307315569605129889866377984),
  (⟨0,1,2,0⟩, -10133303003186699264868122908387793919934464),
  (⟨0,4,0,0⟩, -389238808455603608205768741440183841736605696),
  (⟨2,2,1,0⟩, 75390700199305784774531952416317124723343360),
  (⟨4,0,2,0⟩, -235633341889009717129843531543250930228428800),
  (⟨4,3,0,0⟩, -167512679280446511734210104181492633771507712),
  (⟨1,1,2,0⟩, 89095206869619005218877875258259915781439488),
  (⟨1,4,0,0⟩, 1133714545114323529012312846230166248796283904),
  (⟨3,2,1,0⟩, -3212082742474943139953527170222459223277568),
  (⟨5,0,2,0⟩, 33331048829422601447638841521097533851307008),
  (⟨5,3,0,0⟩, 54415686936235036474122079150194246504953856),
  (⟨9,2,0,0⟩, -1556657286966695745159582089166218780746752),
  (⟨0,0,3,0⟩, 529720635361733863782916067851899114447962112),
  (⟨0,3,1,0⟩, 196470625368604648782347981089130344593752064),
  (⟨2,1,2,0⟩, -30278265754415657798485806687345114253099008),
  (⟨2,4,0,0⟩, 212190921328435278191655388254010885485330432),
  (⟨4,2,1,0⟩, 16201814420007865847097600065947263502909440),
  (⟨6,0,2,0⟩, 13344120207623956775173045000867491011002368),
  (⟨6,3,0,0⟩, 17164027641853862798774486200049901341048832),
  (⟨10,2,0,0⟩, 1198593244439408382675140179127662238269440),
  (⟨1,0,3,0⟩, 92928142324810569657324774390252193707982848),
  (⟨1,3,1,0⟩, 6643301622889112995834720002439272984477696),
  (⟨3,1,2,0⟩, 1723449854402539771157294603904123792261120),
  (⟨3,4,0,0⟩, 15356291149317669253387343442731875411427328),
  (⟨5,2,1,0⟩, 166680061619381097371406065083686963904512),
  (⟨7,0,2,0⟩, 2469940583184056769221330600577272666652672),
  (⟨7,3,0,0⟩, 1153260936104979466177540348283662702215168),
  (⟨11,2,0,0⟩, 79638925326688402384957016430394113785856),
  (⟨13,0,1,0⟩, 92583962984793240677520828112600691638272),
  (⟨0,5,0,0⟩, 12738654595132186239661100773388401936171008),
  (⟨2,0,3,0⟩, -8122771827194364243887788621901743874113536),
  (⟨2,3,1,0⟩, 2087592786930665297701716007441387342528512),
  (⟨4,1,2,0⟩, -557424480593231164187378213255064456265728),
  (⟨4,4,0,0⟩, 1003686386426252393607144713082078511497216),
  (⟨6,2,1,0⟩, 108286530789995517362580835702163663486976),
  (⟨8,0,2,0⟩, 10579341469937563397995077342739958857728),
  (⟨8,3,0,0⟩, 72808116753140366340809096636892111175680),
  (⟨12,2,0,0⟩, 1068173456389822927887692907924286341120),
  (⟨14,0,1,0⟩, 1012590322930480146162875869996964118528),
  (⟨1,5,0,0⟩, 3551838673900115519392107721976557219086336),
  (⟨3,0,3,0⟩, -3543076178333058660089618659383856594944000),
  (⟨3,3,1,0⟩, 410576166872273221297055614179310200422400),
  (⟨5,1,2,0⟩, -210662833599905609471748757921185247789056),
  (⟨5,4,0,0⟩, 306560279337754802278453955119726102315008),
  (⟨7,2,1,0⟩, 45045777027700299396778141808088940806144),
  (⟨9,0,2,0⟩, -76371528664533665682537291509394837602304),
  (⟨9,3,0,0⟩, 29154527708553609935457332232036575870976),
  (⟨13,2,0,0⟩, 2637046578336194381705038224677155110912),
  (⟨15,0,1,0⟩, -184745833155121198663448331612812476416),
  (⟨0,1,3,0⟩, -324420407709921161634114882195645429448704),
  (⟨0,4,1,0⟩, 145574431579912640803824932281648983048192),
  (⟨2,5,0,0⟩, 611836135147076948658568589645574825836544),
  (⟨4,0,3,0⟩, -339983395716610876084688970234007042129920),
  (⟨4,3,1,0⟩, 17911652956618000029943909862942844125184),
  (⟨6,1,2,0⟩, -10636449297636930122260366657090542895104),
  (⟨6,4,0,0⟩, 57068520533137532869897759896262517194752),
  (⟨8,2,1,0⟩, 2323277898276806272613199290961607262208),
  (⟨10,0,2,0⟩, -13517516987913381734754786758151892893696),
  (⟨10,3,0,0⟩, 6065601315829693366826038845068707627008),
  (⟨14,2,0,0⟩, 746318873192416667914329577622618505216),
  (⟨16,0,1,0⟩, -443185387401538755094181944045439287296),
  (⟨18,1,0,0⟩, 96803245761533594692216637123400302592)
]

/-! ## The dual test on arbitrary series -/

def constantTerm : Poly → ℤ
  | [] => 0
  | (i,b) :: p => (if i = origin then b else 0) + constantTerm p

theorem pair_unit (p : Poly) :
    pair p (unitSeries : Series R) = (constantTerm p : R) := by
  induction p with
  | nil => simp [pair, constantTerm]
  | cons q p ih =>
    rcases q with ⟨i,b⟩
    rw [pair, ih, constantTerm]
    by_cases h : i = origin <;> simp [unitSeries, h]

def value (u p : Poly) := constantTerm (pull p u)

theorem pair_coeff (u p : Poly) :
    pair u (coeff p : Series R) = (value u p : R) := by
  rw [coeff, ← pair_pull, pair_unit]; rfl

theorem pair_add (u : Poly) (a b : Series R) :
    pair u (fun i => a i + b i) = pair u a + pair u b := by
  induction u with
  | nil => simp [pair]
  | cons q u ih =>
    rcases q with ⟨i,c⟩
    rw [pair, pair, pair, ih]
    ring

theorem pair_scale (u : Poly) (k : R) (a : Series R) :
    pair u (fun i => k * a i) = k * pair u a := by
  induction u with
  | nil => simp [pair]
  | cons q u ih =>
    rcases q with ⟨i,c⟩
    rw [pair, pair, ih]
    ring

def small (u : Poly) := u.all fun q => weight q.1 < 23

def Agree (a b : Series R) := ∀ i, weight i < 23 → a i = b i

theorem pair_agree {u : Poly} (hu : small u = true)
    {a b : Series R} (h : Agree a b) : pair u a = pair u b := by
  induction u with
  | nil => rfl
  | cons q u ih =>
    rcases q with ⟨i,c⟩
    simp [small] at hu
    rw [pair, pair, h i hu.1, ih (by simpa [small] using hu.2)]

structure Detector (u p : Poly) : Prop where
  supported : small u = true
  unit : zeroTest (pull p u) = true
  t : zeroTest (pull (partialD dt p) u) = true
  y : zeroTest (pull (partialD dy p) u) = true
  z : zeroTest (pull (partialD dz p) u) = true
  x : zeroTest (pull (partialD dx p) u) = true

/-- Coefficientwise extended contact ideal modulo W≥23. The common
coefficient κ allows for a denominator on the polynomial itself.
Multipliers are arbitrary formal series, without order constraints. -/
def InContact (p : Poly) (κ : R) (f : Series R) : Prop :=
  ∃ a b c d e : Series R, Agree f fun i => κ *
    (times p a i + times (partialD dt p) b i + times (partialD dy p) c i +
     times (partialD dz p) d i + times (partialD dx p) e i)

theorem Detector.vanishes {u p : Poly} (h : Detector u p)
    {κ : R} {f : Series R} (hf : InContact p κ f) : pair u f = 0 := by
  obtain ⟨a,b,c,d,e,he⟩ := hf
  rw [pair_agree h.supported he, pair_scale, pair_add, pair_add, pair_add, pair_add,
      pair_zeroTest h.unit, pair_zeroTest h.t, pair_zeroTest h.y, pair_zeroTest h.z,
      pair_zeroTest h.x]
  simp

variable {K : Type*} [Field K] [CharZero K]

def scaled (d : ℕ) (p : Poly) : Series K := fun i => (N : K)⁻¹ ^ d * coeff p i

theorem Detector.separate {u p q : Poly} (h : Detector u p)
    (hne : value u q ≠ 0) (d : ℕ) {κ k : K}
    (hc : InContact p κ fun i => k * scaled d q i) : k = 0 := by
  have hN : (N : K) ≠ 0 := by norm_num [N]
  have hv : (value u q : K) ≠ 0 := Int.cast_ne_zero.mpr hne
  have eqn := h.vanishes hc
  rw [pair_scale, show scaled d q = (fun i => (N : K)⁻¹ ^ d * coeff q i) from rfl,
    pair_scale, pair_coeff] at eqn
  exact (mul_eq_zero.mp eqn).resolve_right
    (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hN)) hv)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem detectH1 : Detector sepH1 initial := by
  constructor <;> decide +kernel

theorem detectDelta : Detector sepDelta equation := by
  constructor <;> decide +kernel

theorem sepH1_value : value sepH1 nextPart = 13024 * N^8 := by decide +kernel

theorem sepDelta_value : value sepDelta delta =
    -31987685080863926513344392360726469017600 * N^11 := by decide +kernel

/-- Even modulo W≥23, H₁* is not in the extended contact ideal of H*. -/
theorem h1_nonmember :
    ¬ InContact initial ((N : K)⁻¹ ^ 8) (scaled 8 nextPart) := by
  intro hc
  have hn : value sepH1 nextPart ≠ 0 := by rw [sepH1_value]; norm_num [N]
  have he : InContact initial ((N : K)⁻¹ ^ 8) (fun i => (1 : K) * scaled 8 nextPart i) :=
    by simpa only [one_mul] using hc
  exact one_ne_zero (detectH1.separate hn 8 he)

/-- The infinitesimal Cartan variation cannot be removed, even allowing
all four coordinate directions and multiplication by an arbitrary unit. -/
theorem delta_nonmember :
    ¬ InContact equation ((N : K)⁻¹ ^ 8) (scaled 11 delta) := by
  intro hc
  have hn : value sepDelta delta ≠ 0 := by rw [sepDelta_value]; norm_num [N]
  have he : InContact equation ((N : K)⁻¹ ^ 8) (fun i => (1 : K) * scaled 11 delta i) :=
    by simpa only [one_mul] using hc
  exact one_ne_zero (detectDelta.separate hn 11 he)

end HigherReconstruction.D5Contact
