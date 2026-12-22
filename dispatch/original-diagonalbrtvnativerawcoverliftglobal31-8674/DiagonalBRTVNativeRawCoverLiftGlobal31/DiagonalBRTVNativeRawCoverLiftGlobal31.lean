import HigherReconstruction.DiagonalBRTVNativeRawCoverLiftDescentCells31

/-! Glue a raw Cover lifting along its already coherent integer rows.
Above the actual source bound the zero maps work because that source
term is subsingleton. The chosen top component is retained literally. -/
noncomputable section
namespace HigherReconstruction.DiagonalTower

universe u v
variable {R : Type u} [CommRing R] {A B P : Cochain.{u,v} R}

private theorem rawCoverLift_chainExt31 {f g : Chain P B} (h : f.app = g.app) : f = g := by
  cases f
  cases g
  cases h
  rfl

theorem actualRawProjectiveUpperCoverLift31 {p : Chain A B} {g : Chain P B}
    (hp : Cover p) (hP : ∀ n, Module.Projective R (P.X n))
    {U : ℤ} (top : RawCoverLiftCell31 p g U)
    (hAbove : ∀ n, U < n → Subsingleton (P.X n)) :
    ∃ f : Chain P A, Chain.comp p f = g ∧ f.app U = top.current := by
  let L (n : ℤ) : P.X n →ₗ[R] A.X n :=
    if h : n ≤ U then (RawCoverLiftCell31.atIndex hp hP top h).current else 0
  have below (n : ℤ) (hn : n ≤ U) :
      L n = (RawCoverLiftCell31.atIndex hp hP top hn).current := dif_pos hn
  let f : Chain P A := {
    app := L
    comm n x := by
      change A.d n (L n x) = L (n + 1) (P.d n x)
      by_cases hn : n ≤ U
      · rw [below n hn]
        have hrow := (RawCoverLiftCell31.atIndex hp hP top hn).comm x
        by_cases hs : n + 1 ≤ U
        · rw [below (n + 1) hs]
          exact hrow.trans (congrArg (fun e : P.X (n + 1) →ₗ[R] A.X (n + 1) =>
            e (P.d n x)) (RawCoverLiftCell31.atIndex_successor hp hP top hs))
        · have hx : P.d n x = 0 :=
            @Subsingleton.elim _ (hAbove (n + 1) (by omega)) _ _
          simpa only [hx,map_zero] using hrow
      · have hx : x = 0 := @Subsingleton.elim _ (hAbove n (by omega)) _ _
        simp only [hx,map_zero] }
  have happ : (Chain.comp p f).app = g.app := by
    funext n
    apply LinearMap.ext
    intro x
    change p.app n (L n x) = g.app n x
    by_cases hn : n ≤ U
    · rw [below n hn]
      exact (RawCoverLiftCell31.atIndex hp hP top hn).hits x
    · have hx : x = 0 := @Subsingleton.elim _ (hAbove n (by omega)) _ _
      simp only [hx,map_zero]
  have htop : L U = top.current :=
    (below U (le_refl U)).trans
      (congrArg (fun c : RawCoverLiftCell31 p g U => c.current)
        (RawCoverLiftCell31.atIndex_top hp hP top))
  exact ⟨f,rawCoverLift_chainExt31 happ,htop⟩

#print axioms actualRawProjectiveUpperCoverLift31
end HigherReconstruction.DiagonalTower
end
