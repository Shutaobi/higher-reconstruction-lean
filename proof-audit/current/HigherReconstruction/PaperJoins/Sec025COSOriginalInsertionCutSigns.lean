import HigherReconstruction.LQProof

/-! Desuspension exponents on the actual lists, insertion sites, and cuts.
This is integer arithmetic only, not an A∞ category or a COS assumption. -/
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable

open BarTriangular BarVariation

universe u
variable {A : Type u}

/-- Koszul exponent for desuspending all letters, in native left-to-right order. -/
def cosDesuspGamma21 (g : A → ℤ) : List A → ℤ
  | [] => 0
  | a :: w => (w.length : ℤ) * g a + cosDesuspGamma21 g w

theorem cosDesuspGamma_append21 (g : A → ℤ) (x y : List A) :
    cosDesuspGamma21 g (x ++ y) =
      cosDesuspGamma21 g x + cosDesuspGamma21 g y + (y.length : ℤ) * degree g x := by
  induction x with
  | nil => simp [cosDesuspGamma21, degree]
  | cons a x ih =>
    change ((x ++ y).length : ℤ) * g a + cosDesuspGamma21 g (x ++ y) =
      ((x.length : ℤ) * g a + cosDesuspGamma21 g x) + cosDesuspGamma21 g y +
        (y.length : ℤ) * degree g (a :: x)
    have hd : degree g (a :: x) = g a + degree g x := by simp [degree]
    rw [List.length_append, Nat.cast_add, ih, hd]
    ring

/-- For an ACTUAL insertion with the original operation degree +1, compare
COS (1.3)/(1.5) with the original insertAt prefix sign. The difference is
written as twice its integer value, not tested only at bounded arities. -/
theorem originalCOSInsertionExponent21 (g : A → ℤ) {w x y z : List A} {t : A}
    (site : (x,y,z) ∈ insertionSites w) (ht : g t = degree g y + 1) :
    cosDesuspGamma21 g y + cosDesuspGamma21 g (x ++ (t :: z)) +
        (z.length : ℤ) + (y.length : ℤ) * (x.length : ℤ) +
        (2 - (y.length : ℤ)) * (degree g x + (x.length : ℤ)) =
      cosDesuspGamma21 g w + degree g x +
        2 * ((1 - (y.length : ℤ)) * degree g x + (x.length : ℤ) + (z.length : ℤ)) := by
  have flat : (x ++ y) ++ z = w := by
    simpa only [List.append_assoc] using (mem_insertionSites.mp site).1
  have head : cosDesuspGamma21 g (t :: z) =
      (z.length : ℤ) * g t + cosDesuspGamma21 g z := rfl
  have len : ((t :: z).length : ℤ) = (z.length : ℤ) + 1 := by simp
  rw [← flat, cosDesuspGamma_append21 g x (t :: z),
      cosDesuspGamma_append21 g (x ++ y) z, cosDesuspGamma_append21 g x y,
      degree_append, head, len, ht]
  ring

/-- Sum over ordered pairs of positions i < j. -/
def cosOrderedPairs21 {B : Type u} (f : B → B → ℤ) : List B → ℤ
  | [] => 0
  | b :: p => (p.map (f b)).sum + cosOrderedPairs21 f p

private theorem cosFlatLength21 (p : List (List A)) (x : ℤ) :
    (p.flatten.length : ℤ) * x = (p.map fun b => (b.length : ℤ) * x).sum := by
  induction p with
  | nil => simp
  | cons b p ih =>
    change ((b ++ p.flatten).length : ℤ) * x = _
    simp only [List.length_append, Nat.cast_add, add_mul, ih, List.map_cons, List.sum_cons]

theorem cosDesuspGamma_flatten21 (g : A → ℤ) (p : List (List A)) :
    cosDesuspGamma21 g p.flatten = (p.map (cosDesuspGamma21 g)).sum +
      cosOrderedPairs21 (fun x y : List A => (y.length : ℤ) * degree g x) p := by
  induction p with
  | nil => simp [cosDesuspGamma21, cosOrderedPairs21]
  | cons b p ih =>
    change cosDesuspGamma21 g (b ++ p.flatten) = _
    rw [cosDesuspGamma_append21, ih, cosFlatLength21, List.map_cons, List.sum_cons]
    change _ = (cosDesuspGamma21 g b + (p.map (cosDesuspGamma21 g)).sum) +
      ((p.map fun y => (y.length : ℤ) * degree g b).sum +
        cosOrderedPairs21 (fun x y : List A => (y.length : ℤ) * degree g x) p)
    ring

private theorem cosMapTwice21 {B : Type u} (p : List B) (f g h : B → ℤ)
    (q : ∀ x, f x = g x + 2 * h x) :
    (p.map f).sum = (p.map g).sum + 2 * (p.map h).sum := by
  induction p with
  | nil => simp
  | cons b p ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [q b, ih]
    ring

private theorem cosPairsTwice21 {B : Type u} (p : List B)
    (f g h : B → B → ℤ) (q : ∀ x y, f x y = g x y + 2 * h x y) :
    cosOrderedPairs21 f p = cosOrderedPairs21 g p + 2 * cosOrderedPairs21 h p := by
  induction p with
  | nil => simp [cosOrderedPairs21]
  | cons b p ih =>
    change (p.map (f b)).sum + cosOrderedPairs21 f p =
      ((p.map (g b)).sum + cosOrderedPairs21 g p) +
        2 * ((p.map (h b)).sum + cosOrderedPairs21 h p)
    rw [cosMapTwice21 p _ _ _ (q b), ih]
    ring

/-- The three terms are, respectively, the printed COS partition sign, the
graded tensor-of-functors sign, and the output-operation desuspension. -/
def cosOrdinaryPair21 (g : A → ℤ) (x y : List A) : ℤ :=
  (1 - (y.length : ℤ)) * (x.length : ℤ) +
    (1 - (y.length : ℤ)) * (degree g x + (x.length : ℤ)) + degree g x

def cosPairCarry21 (g : A → ℤ) (x y : List A) : ℤ :=
  (1 - (y.length : ℤ)) * (degree g x + (x.length : ℤ))

/-- On each ordered partition ACTUALLY used by the native expand, exactly
the common word exponent remains modulo 2. The empty-list arithmetic causes
no identification of the several empty colored paths. -/
theorem originalCOSCutExponent21 (g : A → ℤ) {w : List A} {p : List (List A)}
    (hp : p ∈ cuts w) :
    (p.map (cosDesuspGamma21 g)).sum + cosOrderedPairs21 (cosOrdinaryPair21 g) p =
      cosDesuspGamma21 g w + 2 * cosOrderedPairs21 (cosPairCarry21 g) p := by
  have flat := (cut_blocks hp).1
  have eqn := cosPairsTwice21 p (cosOrdinaryPair21 g)
    (fun x y : List A => (y.length : ℤ) * degree g x) (cosPairCarry21 g)
    (by intro x y; unfold cosOrdinaryPair21 cosPairCarry21; ring)
  rw [← flat, cosDesuspGamma_flatten21, eqn]
  ring

#print axioms originalCOSInsertionExponent21
#print axioms originalCOSCutExponent21

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Composable
