import ZeckendorfGame

/-!
# Player 2 wins the Zeckendorf game

Theorem 1.7 of Baird-Smith, Epstein, Flint and Miller, *The Zeckendorf Game* (arXiv:1809.04881):
for all `n > 2`, Player 2 has a winning strategy.  The players alternate, Player 1 moves first
from `n` copies of `F₁`, and whoever moves last wins.

`Wins s` says that the player about to move from `s` has a winning strategy, and `Loses s` that
the other player has one.  Since Player 1 is about to move from the starting state, the theorem
is `Loses (start n)`.

Main results:

* `wins_or_loses`, `not_wins_of_loses`: from every state exactly one of the two players has a
  winning strategy.
* `player_two_wins`: `Loses (start n)` for all `n > 2`.
* `player_one_wins_two`: `Wins (start 2)`.

The proof of `player_two_wins` follows the paper: the game-tree argument for `n ≥ 9`
(`loses_st_of_nine_le`) and a finite check for `2 < n < 9` (`loses_st_small`), which is done
here by `decide` on a boolean evaluation of the game tree.
-/

namespace ZeckendorfGame

open Finsupp

noncomputable section

/-! ## Winning and losing states -/

mutual
/-- `Wins s`: the player about to move from `s` has a winning strategy: some move leads to a
state from which the player about to move loses. -/
inductive Wins : State → Prop
  | intro {s t : State} : Move s t → Loses t → Wins s
/-- `Loses s`: the player about to move from `s` loses against best play: every move leads to a
state from which the player about to move wins.  A state with no move is of this kind: the
player who made the last move has won. -/
inductive Loses : State → Prop
  | intro {s : State} : (∀ t, Move s t → Wins t) → Loses s
end

theorem wins_iff {s : State} : Wins s ↔ ∃ t, Move s t ∧ Loses t :=
  ⟨fun h => by cases h with | intro hm hl => exact ⟨_, hm, hl⟩, fun ⟨_, hm, hl⟩ => .intro hm hl⟩

theorem loses_iff {s : State} : Loses s ↔ ∀ t, Move s t → Wins t :=
  ⟨fun h => by cases h with | intro h => exact h, fun h => .intro h⟩

/-- A state with no move is lost for the player about to move. -/
theorem Terminal.loses {s : State} (h : Terminal s) : Loses s :=
  loses_iff.2 fun t ht => absurd ht (h t)

/-- From every state, one of the two players has a winning strategy. -/
theorem wins_or_loses (s : State) : Wins s ∨ Loses s := by
  induction s using move_wellFounded.induction with
  | h s ih =>
    by_cases h : ∃ t, Move s t ∧ Loses t
    · exact Or.inl (wins_iff.2 h)
    · refine Or.inr (loses_iff.2 fun t ht => ?_)
      rcases ih t ht with hw | hl
      · exact hw
      · exact absurd ⟨t, ht, hl⟩ h

/-- No state is both won and lost for the player about to move. -/
theorem not_wins_of_loses {s : State} : Loses s → ¬ Wins s := by
  induction s using move_wellFounded.induction with
  | h s ih =>
    intro hl hw
    obtain ⟨t, ht, htl⟩ := wins_iff.1 hw
    exact ih t ht htl (loses_iff.1 hl t ht)

theorem loses_iff_not_wins {s : State} : Loses s ↔ ¬ Wins s :=
  ⟨not_wins_of_loses, fun h => (wins_or_loses s).resolve_left h⟩

/-! ## States with all terms among `F₁, …, F₅` -/

/-- The state with `a` copies of `F₁`, `b` of `F₂`, `c` of `F₃`, `d` of `F₄`, `e` of `F₅`. -/
def st (a b c d e : ℕ) : State :=
  single 1 a + single 2 b + single 3 c + single 4 d + single 5 e

theorem st_apply (a b c d e j : ℕ) :
    st a b c d e j =
      if 1 = j then a else if 2 = j then b else if 3 = j then c else if 4 = j then d
      else if 5 = j then e else 0 := by
  simp only [st, Finsupp.add_apply, single_apply]
  split_ifs <;> omega

@[simp] theorem st_apply_one (a b c d e : ℕ) : st a b c d e 1 = a := by simp [st_apply]
@[simp] theorem st_apply_two (a b c d e : ℕ) : st a b c d e 2 = b := by simp [st_apply]
@[simp] theorem st_apply_three (a b c d e : ℕ) : st a b c d e 3 = c := by simp [st_apply]
@[simp] theorem st_apply_four (a b c d e : ℕ) : st a b c d e 4 = d := by simp [st_apply]
@[simp] theorem st_apply_five (a b c d e : ℕ) : st a b c d e 5 = e := by simp [st_apply]

theorem start_eq_st (n : ℕ) : start n = st n 0 0 0 0 := by simp [start, st]

/-- Pointwise evaluation of expressions in `st`, `single`, `+`, `-`, finished by `omega`. -/
macro "st_omega" : tactic =>
  `(tactic| (simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, st_apply,
               Nat.reduceAdd]
             split_ifs <;> omega))

/-- The moves from a state with terms among `F₁, …, F₅`, when no move produces `F₆`. -/
theorem move_st_iff {a b c d e : ℕ} {t : State} (hok : e ≤ 1 ∧ (d = 0 ∨ e = 0)) :
    Move (st a b c d e) t ↔
      (2 ≤ a ∧ t = st (a - 2) (b + 1) c d e) ∨
      (1 ≤ a ∧ 1 ≤ b ∧ t = st (a - 1) (b - 1) (c + 1) d e) ∨
      (1 ≤ b ∧ 1 ≤ c ∧ t = st a (b - 1) (c - 1) (d + 1) e) ∨
      (1 ≤ c ∧ 1 ≤ d ∧ t = st a b (c - 1) (d - 1) (e + 1)) ∨
      (2 ≤ b ∧ t = st (a + 1) (b - 2) (c + 1) d e) ∨
      (2 ≤ c ∧ t = st (a + 1) b (c - 2) (d + 1) e) ∨
      (2 ≤ d ∧ t = st a (b + 1) c (d - 2) (e + 1)) := by
  unfold Move
  rw [combine_iff, split_iff]
  constructor
  · rintro ((⟨h, rfl⟩ | ⟨i, hi, h1, h2, rfl⟩) | (⟨h, rfl⟩ | ⟨i, hi, h, rfl⟩))
    · rw [st_apply_one] at h
      exact Or.inl ⟨h, by ext j; st_omega⟩
    · have hi4 : i ≤ 4 := by
        by_contra hc
        rw [st_apply] at h2
        split_ifs at h2 <;> omega
      interval_cases i
      · simp only [Nat.reduceAdd, st_apply_one, st_apply_two] at h1 h2
        exact Or.inr (Or.inl ⟨h1, h2, by ext j; st_omega⟩)
      · simp only [Nat.reduceAdd, st_apply_two, st_apply_three] at h1 h2
        exact Or.inr (Or.inr (Or.inl ⟨h1, h2, by ext j; st_omega⟩))
      · simp only [Nat.reduceAdd, st_apply_three, st_apply_four] at h1 h2
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, by ext j; st_omega⟩)))
      · simp only [Nat.reduceAdd, st_apply_four, st_apply_five] at h1 h2
        omega
    · rw [st_apply_two] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by ext j; st_omega⟩))))
    · have hi3 : i ≤ 3 := by
        by_contra hc
        rw [st_apply] at h
        split_ifs at h <;> omega
      interval_cases i
      · simp only [Nat.reduceAdd, st_apply_three] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by ext j; st_omega⟩)))))
      · simp only [Nat.reduceAdd, st_apply_four] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, by ext j; st_omega⟩)))))
      · simp only [Nat.reduceAdd, st_apply_five] at h
        omega
  · rintro (⟨h, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ |
      ⟨h, rfl⟩)
    · exact Or.inl (Or.inl ⟨by simpa using h, by ext j; st_omega⟩)
    · exact Or.inl (Or.inr ⟨1, le_rfl, by simpa using h1, by simpa using h2, by ext j; st_omega⟩)
    · exact Or.inl (Or.inr ⟨2, by omega, by simpa using h1, by simpa using h2,
        by ext j; st_omega⟩)
    · exact Or.inl (Or.inr ⟨3, by omega, by simpa using h1, by simpa using h2,
        by ext j; st_omega⟩)
    · exact Or.inr (Or.inl ⟨by simpa using h, by ext j; st_omega⟩)
    · exact Or.inr (Or.inr ⟨1, le_rfl, by simpa using h, by ext j; st_omega⟩)
    · exact Or.inr (Or.inr ⟨2, by omega, by simpa using h, by ext j; st_omega⟩)

/-- `Loses` for a state with terms among `F₁, …, F₅`, move by move. -/
theorem loses_st_iff {a b c d e : ℕ} (hok : e ≤ 1 ∧ (d = 0 ∨ e = 0)) :
    Loses (st a b c d e) ↔
      (2 ≤ a → Wins (st (a - 2) (b + 1) c d e)) ∧
      (1 ≤ a → 1 ≤ b → Wins (st (a - 1) (b - 1) (c + 1) d e)) ∧
      (1 ≤ b → 1 ≤ c → Wins (st a (b - 1) (c - 1) (d + 1) e)) ∧
      (1 ≤ c → 1 ≤ d → Wins (st a b (c - 1) (d - 1) (e + 1))) ∧
      (2 ≤ b → Wins (st (a + 1) (b - 2) (c + 1) d e)) ∧
      (2 ≤ c → Wins (st (a + 1) b (c - 2) (d + 1) e)) ∧
      (2 ≤ d → Wins (st a (b + 1) c (d - 2) (e + 1))) := by
  rw [loses_iff]
  constructor
  · intro h
    exact ⟨fun h1 => h _ ((move_st_iff hok).2 (Or.inl ⟨h1, rfl⟩)),
      fun h1 h2 => h _ ((move_st_iff hok).2 (Or.inr (Or.inl ⟨h1, h2, rfl⟩))),
      fun h1 h2 => h _ ((move_st_iff hok).2 (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩)))),
      fun h1 h2 => h _ ((move_st_iff hok).2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩))))),
      fun h1 => h _ ((move_st_iff hok).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩)))))),
      fun h1 => h _ ((move_st_iff hok).2
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))))),
      fun h1 => h _ ((move_st_iff hok).2
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, rfl⟩)))))))⟩
  · rintro ⟨g1, g2, g3, g4, g5, g6, g7⟩ t ht
    rcases (move_st_iff hok).1 ht with ⟨h, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ |
      ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    exacts [g1 h, g2 h1 h2, g3 h1 h2, g4 h1 h2, g5 h, g6 h, g7 h]

/-- `Wins` for a state with terms among `F₁, …, F₅`, move by move. -/
theorem wins_st_iff {a b c d e : ℕ} (hok : e ≤ 1 ∧ (d = 0 ∨ e = 0)) :
    Wins (st a b c d e) ↔
      (2 ≤ a ∧ Loses (st (a - 2) (b + 1) c d e)) ∨
      (1 ≤ a ∧ 1 ≤ b ∧ Loses (st (a - 1) (b - 1) (c + 1) d e)) ∨
      (1 ≤ b ∧ 1 ≤ c ∧ Loses (st a (b - 1) (c - 1) (d + 1) e)) ∨
      (1 ≤ c ∧ 1 ≤ d ∧ Loses (st a b (c - 1) (d - 1) (e + 1))) ∨
      (2 ≤ b ∧ Loses (st (a + 1) (b - 2) (c + 1) d e)) ∨
      (2 ≤ c ∧ Loses (st (a + 1) b (c - 2) (d + 1) e)) ∨
      (2 ≤ d ∧ Loses (st a (b + 1) c (d - 2) (e + 1))) := by
  rw [wins_iff]
  constructor
  · rintro ⟨t, ht, hl⟩
    rcases (move_st_iff hok).1 ht with ⟨h, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ |
      ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact Or.inl ⟨h, hl⟩
    · exact Or.inr (Or.inl ⟨h1, h2, hl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, hl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, hl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hl⟩)))))
  · rintro (⟨h, hl⟩ | ⟨h1, h2, hl⟩ | ⟨h1, h2, hl⟩ | ⟨h1, h2, hl⟩ | ⟨h, hl⟩ | ⟨h, hl⟩ | ⟨h, hl⟩)
    · exact ⟨_, (move_st_iff hok).2 (Or.inl ⟨h, rfl⟩), hl⟩
    · exact ⟨_, (move_st_iff hok).2 (Or.inr (Or.inl ⟨h1, h2, rfl⟩)), hl⟩
    · exact ⟨_, (move_st_iff hok).2 (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩))), hl⟩
    · exact ⟨_, (move_st_iff hok).2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩)))), hl⟩
    · exact ⟨_, (move_st_iff hok).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))))), hl⟩
    · exact ⟨_, (move_st_iff hok).2
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))))), hl⟩
    · exact ⟨_, (move_st_iff hok).2
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, rfl⟩)))))), hl⟩

theorem Wins.cast {a b c d e a' b' c' d' e' : ℕ} (h : Wins (st a b c d e))
    (h1 : a = a' := by omega) (h2 : b = b' := by omega) (h3 : c = c' := by omega)
    (h4 : d = d' := by omega) (h5 : e = e' := by omega) : Wins (st a' b' c' d' e') := by
  subst h1 h2 h3 h4 h5
  exact h

theorem Loses.cast {a b c d e a' b' c' d' e' : ℕ} (h : Loses (st a b c d e))
    (h1 : a = a' := by omega) (h2 : b = b' := by omega) (h3 : c = c' := by omega)
    (h4 : d = d' := by omega) (h5 : e = e' := by omega) : Loses (st a' b' c' d' e') := by
  subst h1 h2 h3 h4 h5
  exact h

/-! ## The game-tree argument for `n ≥ 9`

Notation of the paper: `{1^(n-5) ∧ 2 ∧ 3}` is `n - 5` copies of `F₁ = 1`, one `F₂ = 2` and one
`F₃ = 3`; `5 = F₄`.  With `n = m + 9` the nodes used in the proof are

* row 1: `{1^n}` = `st (m + 9) 0 0 0 0`
* row 2: `{1^(n-2) ∧ 2}` = `st (m + 7) 1 0 0 0`
* row 3: `{1^(n-3) ∧ 3}` = `st (m + 6) 0 1 0 0`
* row 4: `{1^(n-5) ∧ 2 ∧ 3}` = `st (m + 4) 1 1 0 0`
* row 5: `{1^(n-5) ∧ 5}` = `st (m + 4) 0 0 1 0` and `{1^(n-6) ∧ 3^2}` = `st (m + 3) 0 2 0 0`
* row 6: `{1^(n-8) ∧ 2 ∧ 3^2}` = `st (m + 1) 1 2 0 0`
* row 7: `{1^(n-7) ∧ 2 ∧ 5}` = `st (m + 2) 1 0 1 0`
-/

/-- Theorem 1.7 for `n ≥ 9`, by the game-tree argument of the paper. -/
theorem loses_st_of_nine_le (m : ℕ) : Loses (st (m + 9) 0 0 0 0) := by
  rcases wins_or_loses (st (m + 9) 0 0 0 0) with hW | hL
  · exfalso
    -- Assume Player 1 wins from `{1^n}`.  Its only child is `{1^(n-2) ∧ 2}`.
    have hX : Loses (st (m + 7) 1 0 0 0) := by
      rcases (wins_st_iff (by omega)).1 hW with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · exact h.cast
      all_goals omega
    -- Hence the player to move wins from its child `{1^(n-3) ∧ 3}`.
    have hA : Wins (st (m + 6) 0 1 0 0) :=
      (((loses_st_iff (by omega)).1 hX).2.1 (by omega) (by omega)).cast
    -- Its only child is `{1^(n-5) ∧ 2 ∧ 3}`.
    have hD : Loses (st (m + 4) 1 1 0 0) := by
      rcases (wins_st_iff (by omega)).1 hA with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · exact h.cast
      all_goals omega
    -- Hence the player to move wins from its children `{1^(n-6) ∧ 3^2}` and `{1^(n-5) ∧ 5}`.
    have hD' := (loses_st_iff (by omega)).1 hD
    have hG : Wins (st (m + 3) 0 2 0 0) := (hD'.2.1 (by omega) (by omega)).cast
    have hE : Wins (st (m + 4) 0 0 1 0) := (hD'.2.2.1 (by omega) (by omega)).cast
    -- The only child of `{1^(n-5) ∧ 5}` is `{1^(n-7) ∧ 2 ∧ 5}`.
    have hH : Loses (st (m + 2) 1 0 1 0) := by
      rcases (wins_st_iff (by omega)).1 hE with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
        ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · exact h.cast
      all_goals omega
    -- `{1^(n-8) ∧ 2 ∧ 3^2}` is a parent of `{1^(n-7) ∧ 2 ∧ 5}`.
    have hK : Wins (st (m + 1) 1 2 0 0) :=
      (wins_st_iff (by omega)).2
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hH.cast⟩))))))
    -- Both children of `{1^(n-6) ∧ 3^2}` are won by the player to move: contradiction.
    have hGL : Loses (st (m + 3) 0 2 0 0) :=
      (loses_st_iff (by omega)).2
        ⟨fun _ => hK.cast, fun _ h => absurd h (by omega), fun h _ => absurd h (by omega),
          fun _ h => absurd h (by omega), fun h => absurd h (by omega), fun _ => hE.cast,
          fun h => absurd h (by omega)⟩
    exact not_wins_of_loses hGL hG
  · exact hL

end

/-! ## The finite check for `2 < n < 9` -/

/-- Boolean evaluation of the game tree on states `st a b c d e`, to depth `k`.
`evalTree k true a b c d e = true` certifies `Loses (st a b c d e)` and
`evalTree k false a b c d e = true` certifies `Wins (st a b c d e)`. -/
def evalTree : ℕ → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | k + 1, true, a, b, c, d, e =>
    (decide (e ≤ 1) && (decide (d = 0) || decide (e = 0))) &&
    (!decide (2 ≤ a) || evalTree k false (a - 2) (b + 1) c d e) &&
    (!(decide (1 ≤ a) && decide (1 ≤ b)) || evalTree k false (a - 1) (b - 1) (c + 1) d e) &&
    (!(decide (1 ≤ b) && decide (1 ≤ c)) || evalTree k false a (b - 1) (c - 1) (d + 1) e) &&
    (!(decide (1 ≤ c) && decide (1 ≤ d)) || evalTree k false a b (c - 1) (d - 1) (e + 1)) &&
    (!decide (2 ≤ b) || evalTree k false (a + 1) (b - 2) (c + 1) d e) &&
    (!decide (2 ≤ c) || evalTree k false (a + 1) b (c - 2) (d + 1) e) &&
    (!decide (2 ≤ d) || evalTree k false a (b + 1) c (d - 2) (e + 1))
  | k + 1, false, a, b, c, d, e =>
    (decide (e ≤ 1) && (decide (d = 0) || decide (e = 0))) &&
    ((decide (2 ≤ a) && evalTree k true (a - 2) (b + 1) c d e) ||
    ((decide (1 ≤ a) && decide (1 ≤ b)) && evalTree k true (a - 1) (b - 1) (c + 1) d e) ||
    ((decide (1 ≤ b) && decide (1 ≤ c)) && evalTree k true a (b - 1) (c - 1) (d + 1) e) ||
    ((decide (1 ≤ c) && decide (1 ≤ d)) && evalTree k true a b (c - 1) (d - 1) (e + 1)) ||
    (decide (2 ≤ b) && evalTree k true (a + 1) (b - 2) (c + 1) d e) ||
    (decide (2 ≤ c) && evalTree k true (a + 1) b (c - 2) (d + 1) e) ||
    (decide (2 ≤ d) && evalTree k true a (b + 1) c (d - 2) (e + 1)))

theorem evalTree_sound (k : ℕ) : ∀ a b c d e : ℕ,
    (evalTree k true a b c d e = true → Loses (st a b c d e)) ∧
    (evalTree k false a b c d e = true → Wins (st a b c d e)) := by
  induction k with
  | zero => intro a b c d e; simp [evalTree]
  | succ k ih =>
    intro a b c d e
    constructor
    · intro h
      simp only [evalTree, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_false_iff] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨hok, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
      refine (loses_st_iff (by omega)).2 ⟨fun g => ?_, fun g g' => ?_, fun g g' => ?_,
        fun g g' => ?_, fun g => ?_, fun g => ?_, fun g => ?_⟩
      · exact (ih _ _ _ _ _).2 (h1.resolve_left (by omega))
      · exact (ih _ _ _ _ _).2 (h2.resolve_left (by omega))
      · exact (ih _ _ _ _ _).2 (h3.resolve_left (by omega))
      · exact (ih _ _ _ _ _).2 (h4.resolve_left (by omega))
      · exact (ih _ _ _ _ _).2 (h5.resolve_left (by omega))
      · exact (ih _ _ _ _ _).2 (h6.resolve_left (by omega))
      · exact (ih _ _ _ _ _).2 (h7.resolve_left (by omega))
    · intro h
      simp only [evalTree, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨hok, h⟩ := h
      refine (wins_st_iff (by omega)).2 ?_
      rcases h with (((((⟨g, h⟩ | ⟨g, h⟩) | ⟨g, h⟩) | ⟨g, h⟩) | ⟨g, h⟩) | ⟨g, h⟩) | ⟨g, h⟩
      · exact Or.inl ⟨g, (ih _ _ _ _ _).1 h⟩
      · exact Or.inr (Or.inl ⟨g.1, g.2, (ih _ _ _ _ _).1 h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨g.1, g.2, (ih _ _ _ _ _).1 h⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨g.1, g.2, (ih _ _ _ _ _).1 h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, (ih _ _ _ _ _).1 h⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, (ih _ _ _ _ _).1 h⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨g, (ih _ _ _ _ _).1 h⟩)))))

/-- Theorem 1.7 for `2 < n < 9`, by evaluating the game tree. -/
theorem loses_st_small (n : ℕ) (h3 : 2 < n) (h9 : n < 9) : Loses (st n 0 0 0 0) := by
  interval_cases n
  · exact (evalTree_sound 12 3 0 0 0 0).1 (by decide)
  · exact (evalTree_sound 12 4 0 0 0 0).1 (by decide)
  · exact (evalTree_sound 12 5 0 0 0 0).1 (by decide)
  · exact (evalTree_sound 12 6 0 0 0 0).1 (by decide)
  · exact (evalTree_sound 12 7 0 0 0 0).1 (by decide)
  · exact (evalTree_sound 12 8 0 0 0 0).1 (by decide)

/-! ## The theorem -/

/-- **Theorem 1.7 of *The Zeckendorf Game*.**  For all `n > 2`, Player 2 has a winning strategy
in the Zeckendorf game on `n`: the player about to move from `n` copies of `F₁`, who is
Player 1, loses. -/
theorem player_two_wins (n : ℕ) (hn : 2 < n) : Loses (start n) := by
  rw [start_eq_st]
  rcases Nat.lt_or_ge n 9 with h | h
  · exact loses_st_small n hn h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    exact loses_st_of_nine_le m

/-- For `n = 2` Player 1 wins: the only move ends the game (footnote 1 of the paper). -/
theorem player_one_wins_two : Wins (start 2) := by
  rw [start_eq_st]
  exact (evalTree_sound 3 2 0 0 0 0).2 (by decide)

end ZeckendorfGame
