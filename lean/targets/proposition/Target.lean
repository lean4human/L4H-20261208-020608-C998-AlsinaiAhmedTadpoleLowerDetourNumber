import Mathlib

open scoped BigOperators

abbrev TadpoleTarget.Vertex (m n : ℕ) := Fin m ⊕ Fin n

open TadpoleTarget

/-- The cycle and the positive-height vertices meet by the edge from c₀ to t₁. -/
def TadpoleTarget.graph (m n : ℕ) : SimpleGraph (Vertex m n) where
  Adj x y := match x, y with
    | .inl a, .inl b => (SimpleGraph.cycleGraph m).Adj a b
    | .inr i, .inr j => (SimpleGraph.pathGraph n).Adj i j
    | .inl a, .inr i | .inr i, .inl a => a.val = 0 ∧ i.val = 0
  symm.symm := by
    rintro (a | i) (b | j) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm
  loopless.irrefl := by
    rintro (a | i) h
    · exact (SimpleGraph.cycleGraph m).loopless.irrefl a h
    · exact (SimpleGraph.pathGraph n).loopless.irrefl i h

/-- The edge lengths of simple paths in the graph. -/
def TadpoleTarget.pathLengths {m n : ℕ} (x y : Vertex m n) : Set ℕ :=
  {k | ∃ p : (graph m n).Walk x y, p.IsPath ∧ p.length = k}

noncomputable def TadpoleTarget.detourDistance {m n : ℕ} (x y : Vertex m n) : ℕ :=
  sSup (pathLengths x y)

/-- Definition 1.1 of Alsinai and Ahmed. -/
def TadpoleTarget.IsDDD {m n : ℕ} (S : Finset (Vertex m n)) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ ∧
    ∀ w ∉ S, ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      detourDistance w u ≠ detourDistance w v

/-- The order set uses maximality under inclusion of vertex sets. -/
def TadpoleTarget.maximalOrders (m n : ℕ) : Set ℕ :=
  {r | ∃ S : Finset (Vertex m n), Maximal IsDDD S ∧ S.card = r}

/-- The longer cyclic offset, with diagonal value zero. -/
def TadpoleTarget.cycleDistance {m : ℕ} (a b : Fin m) : ℕ :=
  max (a - b).val (b - a).val

def TadpoleTarget.cycleDepth {m : ℕ} (u : Fin m) : ℕ :=
  cycleDistance ⟨0, Nat.zero_lt_of_lt u.isLt⟩ u

/-- Singletons, opposite-parity pairs for even m, and nonzero residue classes. -/
def TadpoleTarget.cycleParts (m : ℕ) : Finset (Finset (Fin m)) :=
  ((Finset.univ : Finset (Fin m)).image fun u => {u}) ∪
    ((((Finset.univ : Finset (Fin m × Fin m)).filter fun p =>
        m % 2 = 0 ∧ p.1.val % 2 ≠ p.2.val % 2).image fun p => {p.1, p.2}) ∪
      (((Finset.univ : Finset (Fin m × Fin m)).filter fun p =>
        1 < p.2.val ∧ p.2.val % 2 = 1 ∧ p.2.val ∣ m ∧ 3 ≤ m / p.2.val ∧
          1 ≤ p.1.val ∧ p.1.val < p.2.val).image fun p =>
            Finset.univ.filter fun x => x.val % p.2.val = p.1.val))

def TadpoleTarget.tailParameters (n : ℕ) : Finset (ℕ × ℕ) :=
  insert (0, 1) ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p => p.2 % 2 = 1)

abbrev TadpoleTarget.Index (m : ℕ) := Finset (Fin m) × (ℕ × ℕ)

def TadpoleTarget.indices (m n : ℕ) : Finset (Index m) :=
  TadpoleTarget.cycleParts m ×ˢ TadpoleTarget.tailParameters n

/-- A chosen height passes both the cycle-observer and the tail-observer tests. -/
def TadpoleTarget.mixedTests {m : ℕ} (C : Finset (Fin m)) (a s i : ℕ) : Prop :=
  (∀ u ∈ C, ∀ x : Fin m, x ∉ C → cycleDistance x u ≠ cycleDepth x + i) ∧
    ∀ u ∈ C, cycleDepth u < i → i % 2 = cycleDepth u % 2 →
      cycleDepth u + 2 * a ≤ i ∧ 2 * s ∣ i - cycleDepth u - 2 * a

local instance {m : ℕ} (C : Finset (Fin m)) (a s i : ℕ) : Decidable (mixedTests C a s i) := by
  unfold mixedTests
  infer_instance

/-- The length of the passing prefix of the positive-height progression. -/
def TadpoleTarget.prefixLength {m : ℕ} (n : ℕ) (p : Index m) : ℕ :=
  let a := p.2.1
  let s := p.2.2
  if a = 0 then 0
  else
    ∑ j ∈ Finset.range (1 + (n - a) / s),
      ∏ k ∈ Finset.range (j + 1),
        if mixedTests p.1 a s (a + k * s) then 1 else 0

def TadpoleTarget.weight {m : ℕ} (n : ℕ) (p : Index m) : ℕ :=
  p.1.card + prefixLength n p

/-- An arithmetic test for inclusion of one selected tail prefix in another. -/
def TadpoleTarget.tailIncluded (a s L b t M : ℕ) : Prop :=
  L = 0 ∨ (0 < M ∧ b ≤ a ∧ a + (L - 1) * s ≤ b + (M - 1) * t ∧
    t ∣ a - b ∧ (L = 1 ∨ t ∣ s))

local instance (a s L b t M : ℕ) : Decidable (tailIncluded a s L b t M) := by
  unfold tailIncluded
  infer_instance

def TadpoleTarget.extensionCount {m : ℕ} (n : ℕ) (p : Index m) : ℕ :=
  ∑ q ∈ indices m n,
    (if weight n p < weight n q then 1 else 0) *
    (if p.1 ⊆ q.1 then 1 else 0) *
    (if tailIncluded p.2.1 p.2.2 (prefixLength n p) q.2.1 q.2.2 (prefixLength n q)
      then 1 else 0)

/-- The weights of candidates that have zero strict candidate supersets. -/
def TadpoleTarget.retainedWeights (m n : ℕ) : Finset ℕ :=
  ((indices m n).filter fun p => extensionCount n p = 0).image (weight n)

def TadpoleTarget.zeroIndicator (b : ℕ) : ℕ := 1 / (1 + b)

def TadpoleTarget.indicatorFormula (m n : ℕ) : ℕ :=
  1 + ∑ k ∈ Finset.Icc 1 n, zeroIndicator
    (∑ p ∈ indices m n, (if weight n p ≤ k then 1 else 0) *
      zeroIndicator (extensionCount n p))

/-- Problem 4.3 for tadpoles, in both arithmetic forms with native attainment and lower bound. -/
def wishpool_target_prop : Prop :=
  ∀ (m n : ℕ), 3 ≤ m → 1 ≤ n →
    let d := TadpoleTarget.indicatorFormula m n
    IsLeast (TadpoleTarget.maximalOrders m n) d ∧
      ∃ h : (TadpoleTarget.retainedWeights m n).Nonempty,
        d = (TadpoleTarget.retainedWeights m n).min' h
