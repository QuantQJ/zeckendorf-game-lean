import Mathlib

/-!
# Statements

The definitions and the statements of this repository, with no proofs and no import of any proof
file.  Every claimed theorem is a `def Name : Prop`; `Verify.lean` proves each of them from the
proof files and prints the axioms it depends on.

The definitions below are repeated from the proof files (the file each one comes from is named in
its docstring); `Verify.lean` proves that each one agrees with the definition used in the proofs.

Conventions.

* Fibonacci base (collapse rule): a position `i : ℕ` stands for Mathlib's `Nat.fib i`.
* The game follows Baird-Smith, Epstein, Flint and Miller, *The Zeckendorf Game*
  (arXiv:1809.04881), Definition 1.1.  The paper's Fibonacci numbers are `F₁ = 1`, `F₂ = 2`,
  `Fᵢ₊₁ = Fᵢ + Fᵢ₋₁`, so the paper's `Fᵢ` is `Nat.fib (i + 1)`.
* `Z(n)` is `(Nat.zeckendorf n).length`, with Mathlib's `Nat.zeckendorf`
  (`Mathlib/Data/Nat/Fib/Zeckendorf.lean`): the list of indices `k`, all at least `2`, no two
  consecutive, with `n = ∑ Nat.fib k`.
* `φ` is Mathlib's `Real.goldenRatio`.
-/

namespace Statements

open Finset Real

/-! ## Part 1. The collapse rule `011 → 100` in the Fibonacci base -/

/-- The value of a digit set in the Fibonacci base: `∑ i ∈ s, Nat.fib i`.
(`HarmonicCollapse.lean`, `Constant.HarmonicCollapse.value`.) -/
def fibValue (s : Finset ℕ) : ℕ := ∑ i ∈ s, Nat.fib i

/-- One collapse step: ones at positions `k` and `k + 1` and a zero at `k + 2` become a single
one at `k + 2`.  (`HarmonicCollapse.lean`, `Constant.HarmonicCollapse.Step`.) -/
inductive Step : Finset ℕ → Finset ℕ → Prop
  | mk (s : Finset ℕ) (k : ℕ) (h0 : k ∈ s) (h1 : k + 1 ∈ s) (h2 : k + 2 ∉ s) :
      Step s (insert (k + 2) ((s.erase k).erase (k + 1)))

/-- A state is collapsed when it has no two adjacent ones.
(`HarmonicCollapse.lean`, `Constant.HarmonicCollapse.Collapsed`.) -/
def Collapsed (s : Finset ℕ) : Prop := ∀ k ∈ s, k + 1 ∉ s

/-- `StepN k s t`: the state `t` is reached from `s` in exactly `k` collapse steps.
(`CollapseLength.lean`, `Constant.HarmonicCollapse.StepN`.) -/
inductive StepN : ℕ → Finset ℕ → Finset ℕ → Prop
  | zero (s : Finset ℕ) : StepN 0 s s
  | succ {k : ℕ} {s t u : Finset ℕ} : Step s t → StepN k t u → StepN (k + 1) s u

/-- Paper, Theorem 1(a): a collapse step preserves the value.
Proof: `HarmonicCollapse.lean`, `Constant.HarmonicCollapse.Step.value_eq`. -/
def StepValueEq : Prop :=
  ∀ s t : Finset ℕ, Step s t → fibValue t = fibValue s

/-- Paper, Theorem 1(b): every state reaches a collapsed state after finitely many steps.
Proof: `HarmonicCollapse.lean`, `Constant.HarmonicCollapse.exists_collapsed`. -/
def ExistsCollapsed : Prop :=
  ∀ s : Finset ℕ, ∃ t, Relation.ReflTransGen Step s t ∧ Collapsed t

/-- Paper, Theorem 1(c): if all positions of `s` are at least `2`, every collapsed state reached
from `s` is the set of indices of the Zeckendorf representation of the value of `s`.
Proof: `HarmonicCollapse.lean`, `Constant.HarmonicCollapse.collapse_eq_zeckendorf`. -/
def CollapseEqZeckendorf : Prop :=
  ∀ s t : Finset ℕ, (∀ i ∈ s, 2 ≤ i) → Relation.ReflTransGen Step s t → Collapsed t →
    t = (Nat.zeckendorf (fibValue s)).toFinset

/-- Paper, Theorem 1(c): if all positions of `s` are at least `2`, two collapsed states reached
from `s` are equal.
Proof: `HarmonicCollapse.lean`, `Constant.HarmonicCollapse.collapse_unique`. -/
def CollapseUnique : Prop :=
  ∀ s t₁ t₂ : Finset ℕ, (∀ i ∈ s, 2 ≤ i) →
    Relation.ReflTransGen Step s t₁ → Collapsed t₁ →
    Relation.ReflTransGen Step s t₂ → Collapsed t₂ → t₁ = t₂

/-- Paper, Theorem 1(c): if all positions of `s` are at least `2`, exactly one collapsed state is
reached from `s`.
Proof: `HarmonicCollapse.lean`, `Constant.HarmonicCollapse.existsUnique_collapse`. -/
def ExistsUniqueCollapse : Prop :=
  ∀ s : Finset ℕ, (∀ i ∈ s, 2 ≤ i) → ∃! t, Relation.ReflTransGen Step s t ∧ Collapsed t

/-- Paper, Theorem 1(d): if all positions of `s` are at least `2`, every sequence of collapse
steps from `s` to a collapsed state has exactly `s.card - Z(value s)` steps.
Proof: `CollapseLength.lean`, `Constant.HarmonicCollapse.collapse_length`. -/
def CollapseLength : Prop :=
  ∀ (s t : Finset ℕ) (k : ℕ), (∀ i ∈ s, 2 ≤ i) → StepN k s t → Collapsed t →
    k = s.card - (Nat.zeckendorf (fibValue s)).length

/-- Paper, Theorem 1(d): if all positions of `s` are at least `2`, a collapsed state is reached
from `s` in `s.card - Z(value s)` steps.
Proof: `CollapseLength.lean`, `Constant.HarmonicCollapse.exists_collapse_of_length`. -/
def ExistsCollapseOfLength : Prop :=
  ∀ s : Finset ℕ, (∀ i ∈ s, 2 ≤ i) →
    ∃ t, StepN (s.card - (Nat.zeckendorf (fibValue s)).length) s t ∧ Collapsed t

/-! ## Part 2. The collapse rule in base `φ` -/

/-- The value of a digit set in base `φ`: `∑ i ∈ s, φ ^ i`, with positions in `ℤ`.
(`HarmonicCollapse.lean`, `Constant.HarmonicCollapse.phiValue`.) -/
noncomputable def phiValue (s : Finset ℤ) : ℝ := ∑ i ∈ s, goldenRatio ^ i

/-- One collapse step in base `φ`.
(`HarmonicCollapse.lean`, `Constant.HarmonicCollapse.PhiStep`.) -/
inductive PhiStep : Finset ℤ → Finset ℤ → Prop
  | mk (s : Finset ℤ) (k : ℤ) (h0 : k ∈ s) (h1 : k + 1 ∈ s) (h2 : k + 2 ∉ s) :
      PhiStep s (insert (k + 2) ((s.erase k).erase (k + 1)))

/-- A base-`φ` state is collapsed when it has no two adjacent ones.
(`HarmonicCollapse.lean`, `Constant.HarmonicCollapse.PhiCollapsed`.) -/
def PhiCollapsed (s : Finset ℤ) : Prop := ∀ k ∈ s, k + 1 ∉ s

/-- Paper, Remark 2: a collapse step in base `φ` preserves the value.
Proof: `HarmonicCollapse.lean`, `Constant.HarmonicCollapse.PhiStep.value_eq`. -/
def PhiStepValueEq : Prop :=
  ∀ s t : Finset ℤ, PhiStep s t → phiValue t = phiValue s

/-- Paper, Remark 2: two collapsed base-`φ` states with the same value are equal.
Proof: `HarmonicCollapse.lean`, `Constant.HarmonicCollapse.PhiCollapsed.eq_of_phiValue_eq`. -/
def PhiCollapsedEqOfValueEq : Prop :=
  ∀ s t : Finset ℤ, PhiCollapsed s → PhiCollapsed t → phiValue s = phiValue t → s = t

/-- Paper, Remark 2: in base `φ`, exactly one collapsed state is reached from every state.
Proof: `HarmonicCollapse.lean`, `Constant.HarmonicCollapse.existsUnique_phiCollapse`. -/
def ExistsUniquePhiCollapse : Prop :=
  ∀ s : Finset ℤ, ∃! t, Relation.ReflTransGen PhiStep s t ∧ PhiCollapsed t

/-! ## Part 3. The two-player Zeckendorf game -/

section Game

open Finsupp

/-- A state of the game: `s i` is the number of copies of `Fᵢ` (paper's indexing) in the list.
(`ZeckendorfGame.lean`, `ZeckendorfGame.State`.) -/
abbrev State := ℕ →₀ ℕ

/-- The starting state of the game on `n`: `n` copies of `F₁`.
(`ZeckendorfGame.lean`, `ZeckendorfGame.start`.) -/
noncomputable def start (n : ℕ) : State := single 1 n

/-- Combining moves.

* `ones`: `F₁ ∧ F₁ → F₂` (rule (2)(a) of Definition 1.1 of arXiv:1809.04881).
* `consec`: `Fᵢ ∧ Fᵢ₊₁ → Fᵢ₊₂` for `i ≥ 1` (rule (1), which the paper writes as
  `Fᵢ₋₁ ∧ Fᵢ → Fᵢ₊₁`).

(`ZeckendorfGame.lean`, `ZeckendorfGame.Combine`.) -/
inductive Combine : State → State → Prop
  | ones (r : State) : Combine (r + single 1 2) (r + single 2 1)
  | consec (r : State) (i : ℕ) (hi : 1 ≤ i) :
      Combine (r + single i 1 + single (i + 1) 1) (r + single (i + 2) 1)

/-- Splitting moves.

* `twos`: `F₂ ∧ F₂ → F₁ ∧ F₃` (rule (2)(b)).
* `general`: `Fᵢ₊₂ ∧ Fᵢ₊₂ → Fᵢ ∧ Fᵢ₊₃` for `i ≥ 1` (rule (2)(c), which the paper writes as
  `Fᵢ ∧ Fᵢ → Fᵢ₋₂ ∧ Fᵢ₊₁` for `i ≥ 3`).

(`ZeckendorfGame.lean`, `ZeckendorfGame.Split`.) -/
inductive Split : State → State → Prop
  | twos (r : State) : Split (r + single 2 2) (r + single 1 1 + single 3 1)
  | general (r : State) (i : ℕ) (hi : 1 ≤ i) :
      Split (r + single (i + 2) 2) (r + single i 1 + single (i + 3) 1)

/-- A move of the Zeckendorf game.  (`ZeckendorfGame.lean`, `ZeckendorfGame.Move`.) -/
def Move (s t : State) : Prop := Combine s t ∨ Split s t

/-- A state with no move.  (`ZeckendorfGame.lean`, `ZeckendorfGame.Terminal`.) -/
def Terminal (s : State) : Prop := ∀ t, ¬ Move s t

/-- The sum of `w i` over the list, with multiplicity.
(`ZeckendorfGame.lean`, `ZeckendorfGame.wsum`.) -/
noncomputable def wsum (w : ℕ → ℕ) (s : State) : ℕ := s.sum fun i c => c * w i

/-- The sum of the list: `∑ i, s i * Fᵢ`.  (`ZeckendorfGame.lean`, `ZeckendorfGame.value`.) -/
noncomputable def value (s : State) : ℕ := wsum (fun i => Nat.fib (i + 1)) s

/-- The number of terms of the list.  (`ZeckendorfGame.lean`, `ZeckendorfGame.count`.) -/
noncomputable def count (s : State) : ℕ := wsum (fun _ => 1) s

/-- Weight of one copy of `Fᵢ` in the potential used for termination.
(`ZeckendorfGame.lean`, `ZeckendorfGame.potWeight`.) -/
def potWeight (i : ℕ) : ℕ := if i = 2 then 9 else 3 * i + 2

/-- The potential of a state.  (`ZeckendorfGame.lean`, `ZeckendorfGame.potential`.) -/
noncomputable def potential (s : State) : ℕ := wsum potWeight s

/-- The Zeckendorf decomposition of `n` as a state: `zeckState n j = 1` if `j + 1` occurs in
`Nat.zeckendorf n`, and `0` otherwise (Mathlib lists the indices `k` of the terms `Nat.fib k`,
and `Fⱼ = Nat.fib (j + 1)`).  The last argument is the proof that the function vanishes outside
the given finite set.  (`ZeckendorfGame.lean`, `ZeckendorfGame.zeckState`.) -/
noncomputable def zeckState (n : ℕ) : State :=
  Finsupp.onFinset ((Nat.zeckendorf n).toFinset.image (· - 1))
    (fun j => if j + 1 ∈ Nat.zeckendorf n then 1 else 0) (by
      intro j hj
      have hj' : j + 1 ∈ Nat.zeckendorf n := by
        by_contra hc
        exact hj (by simp [hc])
      exact Finset.mem_image.2 ⟨j + 1, List.mem_toFinset.2 hj', rfl⟩)

/-- `Play L c s t`: a sequence of `L` moves from `s` to `t`, `c` of which are combining moves.
(`ZeckendorfGame.lean`, `ZeckendorfGame.Play`.) -/
inductive Play : ℕ → ℕ → State → State → Prop
  | nil (s : State) : Play 0 0 s s
  | combine {L c : ℕ} {s t u : State} : Combine s t → Play L c t u → Play (L + 1) (c + 1) s u
  | split {L c : ℕ} {s t u : State} : Split s t → Play L c t u → Play (L + 1) c s u

mutual
/-- `Wins s`: the player about to move from `s` has a winning strategy: some move leads to a
state from which the player about to move loses.
(`ZeckendorfWinner.lean`, `ZeckendorfGame.Wins`.) -/
inductive Wins : State → Prop
  | intro {s t : State} : Move s t → Loses t → Wins s
/-- `Loses s`: the player about to move from `s` loses against best play: every move leads to a
state from which the player about to move wins.  A state with no move is of this kind: the
player who made the last move has won.
(`ZeckendorfWinner.lean`, `ZeckendorfGame.Loses`.) -/
inductive Loses : State → Prop
  | intro {s : State} : (∀ t, Move s t → Wins t) → Loses s
end

/-- The state with `a` copies of `F₁`, `b` of `F₂`, `c` of `F₃`, `d` of `F₄`, `e` of `F₅`.
(`ZeckendorfWinner.lean`, `ZeckendorfGame.st`.) -/
noncomputable def st (a b c d e : ℕ) : State :=
  single 1 a + single 2 b + single 3 c + single 4 d + single 5 e

/-- Paper, Theorem 3(a): a move preserves the sum of the list.
Proof: `ZeckendorfGame.lean`, `ZeckendorfGame.Move.value_eq`. -/
def MoveValueEq : Prop :=
  ∀ s t : State, Move s t → value t = value s

/-- Paper, Theorem 3(b): a move lowers the potential.
Proof: `ZeckendorfGame.lean`, `ZeckendorfGame.Move.potential_lt`. -/
def MovePotentialLt : Prop :=
  ∀ s t : State, Move s t → potential t < potential s

/-- Paper, Theorem 3(c): the converse of the move relation is well founded.
Proof: `ZeckendorfGame.lean`, `ZeckendorfGame.move_wellFounded`. -/
def MoveWellFounded : Prop :=
  WellFounded (fun t s : State => Move s t)

/-- Paper, Theorem 3(c): there is no infinite sequence of moves.
Proof: `ZeckendorfGame.lean`, `ZeckendorfGame.no_infinite_play`. -/
def NoInfinitePlay : Prop :=
  ¬ ∃ f : ℕ → State, ∀ k, Move (f k) (f (k + 1))

/-- Paper, Theorem 3(c): from every state, a state with no move is reached.
Proof: `ZeckendorfGame.lean`, `ZeckendorfGame.exists_terminal`. -/
def ExistsTerminal : Prop :=
  ∀ s : State, ∃ t, Relation.ReflTransGen Move s t ∧ Terminal t

/-- Paper, Theorem 4: a state with no move and nothing at index `0` is the Zeckendorf
decomposition of its value.
Proof: `ZeckendorfGame.lean`, `ZeckendorfGame.Terminal.eq_zeckState`. -/
def TerminalEqZeckState : Prop :=
  ∀ s : State, Terminal s → s 0 = 0 → s = zeckState (value s)

/-- Paper, Theorem 4: a state reached from `n` copies of `F₁` has no move if and only if it is the
Zeckendorf decomposition of `n`.
Proof: `ZeckendorfGame.lean`, `ZeckendorfGame.terminal_iff_eq_zeckState`. -/
def TerminalIffEqZeckState : Prop :=
  ∀ (n : ℕ) (t : State), Relation.ReflTransGen Move (start n) t →
    (Terminal t ↔ t = zeckState n)

/-- Paper, Theorem 4: the state `zeckState n` has sum `n`.
Proof: `ZeckendorfGame.lean`, `ZeckendorfGame.value_zeckState`. -/
def ValueZeckState : Prop :=
  ∀ n : ℕ, value (zeckState n) = n

/-- Paper, Theorem 4: the state `zeckState n` has `Z(n)` terms.
Proof: `ZeckendorfGame.lean`, `ZeckendorfGame.count_zeckState`. -/
def CountZeckState : Prop :=
  ∀ n : ℕ, count (zeckState n) = (Nat.zeckendorf n).length

/-- Paper, Theorem 5(a): every complete game on `n` has exactly `n - Z(n)` combining moves.
Proof: `ZeckendorfGame.lean`, `ZeckendorfGame.play_combine_count`. -/
def PlayCombineCount : Prop :=
  ∀ (L c n : ℕ) (t : State), Play L c (start n) t → Terminal t →
    c = n - (Nat.zeckendorf n).length

/-- Paper, Theorem 5(b): every complete game on `n` has at least `n - Z(n)` moves.
Proof: `ZeckendorfGame.lean`, `ZeckendorfGame.play_length_ge`. -/
def PlayLengthGe : Prop :=
  ∀ (L c n : ℕ) (t : State), Play L c (start n) t → Terminal t →
    n - (Nat.zeckendorf n).length ≤ L

/-- Paper, Theorem 5(c): some complete game on `n` has exactly `n - Z(n)` moves, all of them
combining moves.
Proof: `ZeckendorfGame.lean`, `ZeckendorfGame.exists_shortest_play`. -/
def ExistsShortestPlay : Prop :=
  ∀ n : ℕ, ∃ t,
    Play (n - (Nat.zeckendorf n).length) (n - (Nat.zeckendorf n).length) (start n) t ∧
      Terminal t

/-- Paper, Lemma 7: from every state, one of the two players has a winning strategy.
Proof: `ZeckendorfWinner.lean`, `ZeckendorfGame.wins_or_loses`. -/
def WinsOrLoses : Prop :=
  ∀ s : State, Wins s ∨ Loses s

/-- Paper, Lemma 7: no state is both won and lost for the player about to move.
Proof: `ZeckendorfWinner.lean`, `ZeckendorfGame.not_wins_of_loses`. -/
def NotWinsOfLoses : Prop :=
  ∀ s : State, Loses s → ¬ Wins s

/-- Paper, Lemma 9: the moves from a state with terms among `F₁, …, F₅`, when no move
produces `F₆`.
Proof: `ZeckendorfWinner.lean`, `ZeckendorfGame.move_st_iff`. -/
def MoveStIff : Prop :=
  ∀ (a b c d e : ℕ) (t : State), e ≤ 1 ∧ (d = 0 ∨ e = 0) →
    (Move (st a b c d e) t ↔
      (2 ≤ a ∧ t = st (a - 2) (b + 1) c d e) ∨
      (1 ≤ a ∧ 1 ≤ b ∧ t = st (a - 1) (b - 1) (c + 1) d e) ∨
      (1 ≤ b ∧ 1 ≤ c ∧ t = st a (b - 1) (c - 1) (d + 1) e) ∨
      (1 ≤ c ∧ 1 ≤ d ∧ t = st a b (c - 1) (d - 1) (e + 1)) ∨
      (2 ≤ b ∧ t = st (a + 1) (b - 2) (c + 1) d e) ∨
      (2 ≤ c ∧ t = st (a + 1) b (c - 2) (d + 1) e) ∨
      (2 ≤ d ∧ t = st a (b + 1) c (d - 2) (e + 1)))

/-- Paper, Theorem 8, case `n ≥ 9`: the player about to move from `n = m + 9` copies of `F₁`
loses.
Proof: `ZeckendorfWinner.lean`, `ZeckendorfGame.loses_st_of_nine_le`. -/
def LosesStOfNineLe : Prop :=
  ∀ m : ℕ, Loses (st (m + 9) 0 0 0 0)

/-- Paper, Theorem 8, case `2 < n < 9`: the player about to move from `n` copies of `F₁` loses.
Proof: `ZeckendorfWinner.lean`, `ZeckendorfGame.loses_st_small`. -/
def LosesStSmall : Prop :=
  ∀ n : ℕ, 2 < n → n < 9 → Loses (st n 0 0 0 0)

/-- Paper, Theorem 8 (Theorem 1.7 of arXiv:1809.04881): for all `n > 2`, Player 2 has a winning
strategy in the game on `n`; that is, the player about to move from `n` copies of `F₁`, who is
Player 1, loses.
Proof: `ZeckendorfWinner.lean`, `ZeckendorfGame.player_two_wins`. -/
def PlayerTwoWins : Prop :=
  ∀ n : ℕ, 2 < n → Loses (start n)

/-- Paper, Theorem 8: for `n = 2`, Player 1 wins.
Proof: `ZeckendorfWinner.lean`, `ZeckendorfGame.player_one_wins_two`. -/
def PlayerOneWinsTwo : Prop :=
  Wins (start 2)

end Game

/-! ## Part 4. Base-`φ` encodings of the non-negative elements of `ℤ[φ]`

Bergman's base-`φ` representation (1957), for the numbers `a + b φ` with `a`, `b` integers.  The
definitions `phiValue`, `PhiStep`, `PhiCollapsed` are those of Part 2. -/

/-- B1, existence: for integers `a`, `b` with `0 ≤ a + b φ` there is a finite set of integer
positions with no two adjacent whose base-`φ` value is `a + b φ`.
Proof: `BergmanZPhi.lean`, `Constant.HarmonicCollapse.exists_collapsed_encoding_int`. -/
def ExistsCollapsedEncodingInt : Prop :=
  ∀ a b : ℤ, 0 ≤ (a : ℝ) + b * goldenRatio →
    ∃ s : Finset ℤ, PhiCollapsed s ∧ phiValue s = (a : ℝ) + b * goldenRatio

/-- B2, existence and uniqueness: for integers `a`, `b` with `0 ≤ a + b φ` there is exactly one
finite set of integer positions with no two adjacent whose base-`φ` value is `a + b φ`.
Proof: `BergmanZPhi.lean`, `Constant.HarmonicCollapse.existsUnique_encoding_int`. -/
def ExistsUniqueEncodingInt : Prop :=
  ∀ a b : ℤ, 0 ≤ (a : ℝ) + b * goldenRatio →
    ∃! s : Finset ℤ, PhiCollapsed s ∧ phiValue s = (a : ℝ) + b * goldenRatio

/-- B3, converse: the value of every finite digit set is `a + b φ` for some integers `a`, `b`,
and it is non-negative.
Proof: `BergmanZPhi.lean`, `Constant.HarmonicCollapse.phiValue_eq_int`. -/
def PhiValueEqInt : Prop :=
  ∀ s : Finset ℤ,
    ∃ a b : ℤ, phiValue s = (a : ℝ) + b * goldenRatio ∧ 0 ≤ (a : ℝ) + b * goldenRatio

/-- B3: the real number `a + b φ` determines the integers `a` and `b`.
Proof: `BergmanZPhi.lean`, `Constant.HarmonicCollapse.int_coeff_unique`. -/
def IntCoeffUnique : Prop :=
  ∀ a b c d : ℤ, (a : ℝ) + b * goldenRatio = c + d * goldenRatio → a = c ∧ b = d

/-- B3: a real number is the value of a finite digit set if and only if it is non-negative and
of the form `a + b φ` with integers `a`, `b`.
Proof: `BergmanZPhi.lean`, `Constant.HarmonicCollapse.encodable_iff`. -/
def EncodableIff : Prop :=
  ∀ x : ℝ, (∃ s : Finset ℤ, phiValue s = x) ↔
    0 ≤ x ∧ ∃ a b : ℤ, x = (a : ℝ) + b * goldenRatio

/-- The non-negative elements of `ℤ[φ]`, as pairs `(a, b)` of integers with `0 ≤ a + b φ`.
(`BergmanZPhi.lean`, `Constant.HarmonicCollapse.ZPhiNonneg`.) -/
def ZPhiNonneg : Type := {p : ℤ × ℤ // 0 ≤ (p.1 : ℝ) + p.2 * goldenRatio}

/-- B3, the equivalence with pairs: there is a bijection between the collapsed finite digit sets
and the pairs `(a, b)` of integers with `0 ≤ a + b φ`, under which `s` corresponds to `(a, b)`
exactly when `∑ i ∈ s, φ ^ i = a + b φ`.
Proof: `BergmanZPhi.lean`, `Constant.HarmonicCollapse.collapsedEquivZPhiNonneg` and
`collapsedEquivZPhiNonneg_eq_iff`. -/
def CollapsedEquivZPhiNonneg : Prop :=
  ∃ e : {s : Finset ℤ // PhiCollapsed s} ≃ ZPhiNonneg,
    ∀ (s : {s : Finset ℤ // PhiCollapsed s}) (p : ZPhiNonneg),
      e s = p ↔ phiValue s.1 = (p.1.1 : ℝ) + p.1.2 * goldenRatio

/-- The digit multiplicities of a digit set: `1` at each position of `s`.
(`BergmanZPhiAdd.lean`, `Constant.HarmonicCollapse.digits`.) -/
noncomputable def digits (s : Finset ℤ) : ℤ →₀ ℕ := ∑ i ∈ s, Finsupp.single i 1

/-- B4: the value `∑ k, (digits s + digits t) k * φ ^ k` of the digit multiset `s + t` is the sum
of the values of `s` and `t`.
Proof: `BergmanZPhiAdd.lean`, `Constant.HarmonicCollapse.digits_add_sum`. -/
def DigitsAddSum : Prop :=
  ∀ s t : Finset ℤ,
    (digits s + digits t).sum (fun k n => (n : ℝ) * goldenRatio ^ k) = phiValue s + phiValue t

/-- B4, multiplicity form: let `s`, `t`, `u` be collapsed digit sets of values `a + b φ`,
`c + d φ`, `e + f φ`.  Then `(e, f) = (a + c, b + d)` if and only if the value of `u` is the
value of the digit multiset `s + t`.
Proof: `BergmanZPhiAdd.lean`, `Constant.HarmonicCollapse.collapsedEquivZPhiNonneg_add_iff`. -/
def AddIff : Prop :=
  ∀ s t u : Finset ℤ, PhiCollapsed s → PhiCollapsed t → PhiCollapsed u →
    ∀ a b c d e f : ℤ,
      phiValue s = (a : ℝ) + b * goldenRatio →
      phiValue t = (c : ℝ) + d * goldenRatio →
      phiValue u = (e : ℝ) + f * goldenRatio →
      ((e = a + c ∧ f = b + d) ↔
        phiValue u = (digits s + digits t).sum (fun k n => (n : ℝ) * goldenRatio ^ k))

/-- B4, existence and uniqueness of the sum: let `s`, `t` be collapsed digit sets of values
`a + b φ`, `c + d φ`.  Then there is exactly one collapsed digit set of value
`(a + c) + (b + d) φ`.
Proof: `BergmanZPhiAdd.lean`,
`Constant.HarmonicCollapse.existsUnique_collapsedEquivZPhiNonneg_add`. -/
def ExistsUniqueAdd : Prop :=
  ∀ s t : Finset ℤ, PhiCollapsed s → PhiCollapsed t →
    ∀ a b c d : ℤ,
      phiValue s = (a : ℝ) + b * goldenRatio →
      phiValue t = (c : ℝ) + d * goldenRatio →
      ∃! u : Finset ℤ, PhiCollapsed u ∧
        phiValue u = ((a + c : ℤ) : ℝ) + ((b + d : ℤ) : ℝ) * goldenRatio

/-- B4, rewriting form, disjoint case: let `s`, `t`, `u` be collapsed digit sets of values
`a + b φ`, `c + d φ`, `e + f φ`, with `s` and `t` disjoint.  Then `(e, f) = (a + c, b + d)` if
and only if `u` is reached from `s ∪ t` by collapse steps.
Proof: `BergmanZPhiAdd.lean`,
`Constant.HarmonicCollapse.collapsedEquivZPhiNonneg_add_iff_of_disjoint`. -/
def AddIffOfDisjoint : Prop :=
  ∀ s t u : Finset ℤ, PhiCollapsed s → PhiCollapsed t → PhiCollapsed u → Disjoint s t →
    ∀ a b c d e f : ℤ,
      phiValue s = (a : ℝ) + b * goldenRatio →
      phiValue t = (c : ℝ) + d * goldenRatio →
      phiValue u = (e : ℝ) + f * goldenRatio →
      ((e = a + c ∧ f = b + d) ↔ Relation.ReflTransGen PhiStep (s ∪ t) u)

end Statements
