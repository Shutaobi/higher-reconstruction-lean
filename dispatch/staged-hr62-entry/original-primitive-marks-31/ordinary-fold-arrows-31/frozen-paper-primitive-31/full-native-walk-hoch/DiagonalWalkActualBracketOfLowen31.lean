import HigherReconstruction.DiagonalWalkNativeBracketBoundaryLeft31
import HigherReconstruction.DiagonalWalkNativeBracketBoundaryRight31
import HigherReconstruction.DiagonalWalkActualBracketRestriction31

/-! The cohomological bracket in the actual Walk model: choose
representatives only after proving both boundary congruences.  The
chosen outputs are the actual original commutator on all words. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalClasses DiagonalTower
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {p q r : ℤ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 155000

theorem nativeDiffOfHomotopy31 {c d : Cycle L (r+1)} (h : HomotopyAt31 c d) :
    ∃ f : TermsAt L r, Multilinear f ∧
      ∀ {x y : S} {n : ℤ} (w : Walk L x y) (h : w.deg+(r+1)=n),
        c.terms w h-d.terms w h=nativeTermsDiff31 f w h := by
  obtain ⟨f,hf,h⟩ := h
  refine ⟨f,hf,?_⟩
  intro x y n w e
  have h' : w.deg+r+1=n := by omega
  cases h'
  exact (h w rfl).trans (nativeTermsDiff_read31 f w rfl).symm

theorem nativeHomotopyOfDiff31 {c d : Cycle L (r+1)} (f : TermsAt L r) (hf : Multilinear f)
    (hh : ∀ {x y : S} {n : ℤ} (w : Walk L x y) (h : w.deg+(r+1)=n),
      c.terms w h-d.terms w h=nativeTermsDiff31 f w h) : HomotopyAt31 c d := by
  refine ⟨f,hf,?_⟩
  intro x y n w h
  exact (hh w (by omega)).trans (nativeTermsDiff_read31 f w h)

theorem actualWalkCycleBracket_congrLeft31 (Lw : LiteralLowenMuLaw31 L)
    (c c' : Cycle L (p+1)) (d : Cycle L (q+1))
    (h : actualWalkClass31 c=actualWalkClass31 c') :
    actualWalkClass31 (nativeWalkCycleBracket31 Lw c d)=
      actualWalkClass31 (nativeWalkCycleBracket31 Lw c' d) := by
  obtain ⟨a,ha,hd⟩ := nativeDiffOfHomotopy31 ((actualWalkClass31_eq_iff c c').mp h)
  obtain ⟨b,hb,he⟩ := nativeBracket_boundaryLeft31 Lw c.terms c'.terms d.terms c'.linear d.linear d.cycle a ha hd
  exact (actualWalkClass31_eq_iff _ _).mpr (nativeHomotopyOfDiff31 b hb he)

theorem actualWalkCycleBracket_congrRight31 (Lw : LiteralLowenMuLaw31 L)
    (c : Cycle L (p+1)) (d d' : Cycle L (q+1))
    (h : actualWalkClass31 d=actualWalkClass31 d') :
    actualWalkClass31 (nativeWalkCycleBracket31 Lw c d)=
      actualWalkClass31 (nativeWalkCycleBracket31 Lw c d') := by
  obtain ⟨a,ha,hd⟩ := nativeDiffOfHomotopy31 ((actualWalkClass31_eq_iff d d').mp h)
  obtain ⟨b,hb,he⟩ := nativeBracket_boundaryRight31 Lw c.terms d.terms d'.terms c.linear c.cycle d'.linear a ha hd
  exact (actualWalkClass31_eq_iff _ _).mpr (nativeHomotopyOfDiff31 b hb he)

def actualWalkClassRep31 (x : H (actualWalkHochschild31 L) r) : Cycle L r :=
  Classical.choose (actualWalkClass31_surjective x)

theorem actualWalkClassRep31_read (x : H (actualWalkHochschild31 L) r) :
    actualWalkClass31 (actualWalkClassRep31 x)=x :=
  Classical.choose_spec (actualWalkClass31_surjective x)

def actualWalkBracketOfLowen31 (Lw : LiteralLowenMuLaw31 L) : ActualWalkBracket31 L where
  run p q x y := actualWalkClass31 (nativeWalkCycleBracket31 (p:=p) (q:=q) Lw
    (actualWalkClassRep31 x) (actualWalkClassRep31 y))
  rep p q c d := by
    refine ⟨nativeWalkCycleBracket31 (p:=p) (q:=q) Lw c d,fun _ _ => rfl,?_⟩
    let a := actualWalkClassRep31 (actualWalkClass31 c)
    let b := actualWalkClassRep31 (actualWalkClass31 d)
    have h₁ : actualWalkClass31 c=actualWalkClass31 a := (actualWalkClassRep31_read _).symm
    have h₂ : actualWalkClass31 d=actualWalkClass31 b := (actualWalkClassRep31_read _).symm
    exact (actualWalkCycleBracket_congrLeft31 Lw c a d h₁).trans
      (actualWalkCycleBracket_congrRight31 Lw a d b h₂)

#print axioms nativeDiffOfHomotopy31
#print axioms nativeHomotopyOfDiff31
#print axioms actualWalkCycleBracket_congrLeft31
#print axioms actualWalkCycleBracket_congrRight31
#print axioms actualWalkBracketOfLowen31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
