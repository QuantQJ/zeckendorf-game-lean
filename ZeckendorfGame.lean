import CollapseLength

/-!
# The two-player Zeckendorf game

The game of Baird-Smith, Epstein, Flint and Miller, *The Zeckendorf Game* (arXiv:1809.04881),
Definition 1.1.  The paper indexes the Fibonacci numbers by `F₁ = 1`, `F₂ = 2`,
`Fᵢ₊₁ = Fᵢ + Fᵢ₋₁`, so the paper's `Fᵢ` is `Nat.fib (i + 1)`.

A state is a finitely supported function `s : ℕ →₀ ℕ`; `s i` is the number of copies of `Fᵢ` in
the list.  The game on `n` starts from `n` copies of `F₁`.

Main results:

* `Move.value_eq`: a move preserves the sum of the list.
* `move_wellFounded`, `no_infinite_play`: every game terminates.
* `terminal_iff_eq_zeckState`: a state reached from `n` copies of `F₁` has no move if and only if
  it is the Zeckendorf decomposition of `n`.
* `play_combine_count`: every complete game on `n` has exactly `n - Z(n)` combining moves, where
  `Z(n) = (Nat.zeckendorf n).length` is the number of terms of the Zeckendorf decomposition.
* `play_length_ge`, `exists_shortest_play`: every complete game on `n` has at least `n - Z(n)`
  moves, and some complete game has exactly `n - Z(n)` moves.
-/

namespace ZeckendorfGame

open Finsupp

noncomputable section

/-- A state of the game: `s i` is the number of copies of `Fᵢ` (paper's indexing). -/
abbrev State := ℕ →₀ ℕ

/-- The starting state of the game on `n`: `n` copies of `F₁`. -/
def start (n : ℕ) : State := single 1 n

/-- Combining moves.

* `ones`: `F₁ ∧ F₁ → F₂` (rule (2)(a) of Definition 1.1).
* `consec`: `Fᵢ ∧ Fᵢ₊₁ → Fᵢ₊₂` for `i ≥ 1` (rule (1), which the paper writes as
  `Fᵢ₋₁ ∧ Fᵢ → Fᵢ₊₁`). -/
inductive Combine : State → State → Prop
  | ones (r : State) : Combine (r + single 1 2) (r + single 2 1)
  | consec (r : State) (i : ℕ) (hi : 1 ≤ i) :
      Combine (r + single i 1 + single (i + 1) 1) (r + single (i + 2) 1)

/-- Splitting moves.

* `twos`: `F₂ ∧ F₂ → F₁ ∧ F₃` (rule (2)(b)).
* `general`: `Fᵢ₊₂ ∧ Fᵢ₊₂ → Fᵢ ∧ Fᵢ₊₃` for `i ≥ 1` (rule (2)(c), which the paper writes as
  `Fᵢ ∧ Fᵢ → Fᵢ₋₂ ∧ Fᵢ₊₁` for `i ≥ 3`). -/
inductive Split : State → State → Prop
  | twos (r : State) : Split (r + single 2 2) (r + single 1 1 + single 3 1)
  | general (r : State) (i : ℕ) (hi : 1 ≤ i) :
      Split (r + single (i + 2) 2) (r + single i 1 + single (i + 3) 1)

/-- A move of the Zeckendorf game. -/
def Move (s t : State) : Prop := Combine s t ∨ Split s t

/-- A state with no move. -/
def Terminal (s : State) : Prop := ∀ t, ¬ Move s t

/-! ## Weighted sums -/

/-- The sum of `w i` over the list, with multiplicity. -/
def wsum (w : ℕ → ℕ) (s : State) : ℕ := s.sum fun i c => c * w i

theorem wsum_add (w : ℕ → ℕ) (s t : State) : wsum w (s + t) = wsum w s + wsum w t :=
  Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

@[simp] theorem wsum_single (w : ℕ → ℕ) (i c : ℕ) : wsum w (single i c) = c * w i := by
  simp [wsum]

/-- The sum of the list: `∑ i, s i * Fᵢ`. -/
def value (s : State) : ℕ := wsum (fun i => Nat.fib (i + 1)) s

/-- The number of terms of the list. -/
def count (s : State) : ℕ := wsum (fun _ => 1) s

/-- Weight of one copy of `Fᵢ` in the potential used for termination. -/
def potWeight (i : ℕ) : ℕ := if i = 2 then 9 else 3 * i + 2

/-- A natural-number potential that strictly decreases along every move. -/
def potential (s : State) : ℕ := wsum potWeight s

@[simp] theorem value_start (n : ℕ) : value (start n) = n := by
  simp [value, start]

@[simp] theorem count_start (n : ℕ) : count (start n) = n := by
  simp [count, start]

/-! ## Invariants of moves -/

theorem Combine.value_eq {s t : State} (h : Combine s t) : value t = value s := by
  cases h with
  | ones r => simp [value, wsum_add, Nat.fib]
  | consec r i hi =>
    simp only [value, wsum_add, wsum_single, one_mul]
    have := Nat.fib_add_two (n := i + 1)
    rw [show i + 2 + 1 = i + 1 + 2 from rfl, this]
    ring

theorem Split.value_eq {s t : State} (h : Split s t) : value t = value s := by
  cases h with
  | twos r => simp [value, wsum_add, Nat.fib]
  | general r i hi =>
    simp only [value, wsum_add, wsum_single, one_mul]
    have h1 := Nat.fib_add_two (n := i + 1)
    have h2 := Nat.fib_add_two (n := i + 2)
    rw [show i + 3 + 1 = i + 2 + 2 from rfl, h2, show i + 2 + 1 = i + 1 + 2 from rfl, h1]
    ring

/-- Every move preserves the sum of the list. -/
theorem Move.value_eq {s t : State} (h : Move s t) : value t = value s :=
  h.elim Combine.value_eq Split.value_eq

/-- A combining move removes one term. -/
theorem Combine.count_succ {s t : State} (h : Combine s t) : count t + 1 = count s := by
  cases h with
  | ones r => simp [count, wsum_add]
  | consec r i hi => simp [count, wsum_add]

/-- A splitting move keeps the number of terms. -/
theorem Split.count_eq {s t : State} (h : Split s t) : count t = count s := by
  cases h with
  | twos r => simp [count, wsum_add]
  | general r i hi => simp [count, wsum_add]

theorem Combine.potential_lt {s t : State} (h : Combine s t) : potential t < potential s := by
  cases h with
  | ones r => simp [potential, wsum_add, potWeight]
  | consec r i hi =>
    simp only [potential, wsum_add, wsum_single, one_mul, potWeight]
    split_ifs <;> omega

theorem Split.potential_lt {s t : State} (h : Split s t) : potential t < potential s := by
  cases h with
  | twos r => simp [potential, wsum_add, potWeight]
  | general r i hi =>
    simp only [potential, wsum_add, wsum_single, one_mul, potWeight]
    split_ifs <;> omega

/-- The potential strictly decreases along every move. -/
theorem Move.potential_lt {s t : State} (h : Move s t) : potential t < potential s :=
  h.elim Combine.potential_lt Split.potential_lt

/-- No move touches index `0`. -/
theorem Move.zero_eq {s t : State} (h : Move s t) (h0 : s 0 = 0) : t 0 = 0 := by
  rcases h with h | h
  · cases h with
    | ones r => simp at h0 ⊢; exact h0
    | consec r i hi =>
      simp only [Finsupp.add_apply, single_apply] at h0 ⊢
      split_ifs at h0 ⊢ <;> omega
  · cases h with
    | twos r => simp at h0 ⊢; exact h0
    | general r i hi =>
      simp only [Finsupp.add_apply, single_apply] at h0 ⊢
      split_ifs at h0 ⊢ <;> omega

/-! ## Termination -/

/-- **Every game terminates**: the converse of the move relation is well founded. -/
theorem move_wellFounded : WellFounded (fun t s : State => Move s t) :=
  Subrelation.wf (fun {_ _} h => Move.potential_lt h) (InvImage.wf potential Nat.lt_wfRel.wf)

/-- **Every game terminates**: there is no infinite sequence of moves. -/
theorem no_infinite_play : ¬ ∃ f : ℕ → State, ∀ k, Move (f k) (f (k + 1)) := by
  rintro ⟨f, hf⟩
  have h : ∀ k, potential (f k) + k ≤ potential (f 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => have := (hf k).potential_lt; omega
  have := h (potential (f 0) + 1)
  omega

/-- From every state some sequence of moves reaches a state with no move. -/
theorem exists_terminal (s : State) : ∃ t, Relation.ReflTransGen Move s t ∧ Terminal t := by
  induction s using move_wellFounded.induction with
  | _ s ih =>
    by_cases h : Terminal s
    · exact ⟨s, .refl, h⟩
    · unfold Terminal at h
      push Not at h
      obtain ⟨u, hu⟩ := h
      obtain ⟨t, hut, ht⟩ := ih u hu
      exact ⟨t, .head hu hut, ht⟩

theorem value_eq_of_reflTransGen {s t : State} (h : Relation.ReflTransGen Move s t) :
    value t = value s := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => rw [hstep.value_eq, ih]

theorem zero_eq_of_reflTransGen {s t : State} (h : Relation.ReflTransGen Move s t)
    (h0 : s 0 = 0) : t 0 = 0 := by
  induction h with
  | refl => exact h0
  | tail _ hstep ih => exact hstep.zero_eq ih

/-! ## Moves in terms of the counts -/

/-- Evaluate pointwise expressions in `single`, `+`, `-` and finish with `omega`. -/
macro "fs_omega" : tactic =>
  `(tactic| (simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
             split_ifs <;> subst_vars <;> omega))

theorem combine_ones {s : State} (h : 2 ≤ s 1) :
    Combine s (s - single 1 2 + single 2 1) := by
  have e : s - single 1 2 + single 1 2 = s := by ext j; fs_omega
  have := Combine.ones (s - single 1 2)
  rwa [e] at this

theorem combine_consec {s : State} {i : ℕ} (hi : 1 ≤ i) (h1 : 1 ≤ s i) (h2 : 1 ≤ s (i + 1)) :
    Combine s (s - single i 1 - single (i + 1) 1 + single (i + 2) 1) := by
  have e : s - single i 1 - single (i + 1) 1 + single i 1 + single (i + 1) 1 = s := by
    ext j; fs_omega
  have := Combine.consec (s - single i 1 - single (i + 1) 1) i hi
  rwa [e] at this

theorem split_twos {s : State} (h : 2 ≤ s 2) :
    Split s (s - single 2 2 + single 1 1 + single 3 1) := by
  have e : s - single 2 2 + single 2 2 = s := by ext j; fs_omega
  have := Split.twos (s - single 2 2)
  rwa [e] at this

theorem split_general {s : State} {i : ℕ} (hi : 1 ≤ i) (h : 2 ≤ s (i + 2)) :
    Split s (s - single (i + 2) 2 + single i 1 + single (i + 3) 1) := by
  have e : s - single (i + 2) 2 + single (i + 2) 2 = s := by ext j; fs_omega
  have := Split.general (s - single (i + 2) 2) i hi
  rwa [e] at this

/-- The combining moves available in `s`, in terms of the counts. -/
theorem combine_iff {s t : State} :
    Combine s t ↔ (2 ≤ s 1 ∧ t = s - single 1 2 + single 2 1) ∨
      ∃ i, 1 ≤ i ∧ 1 ≤ s i ∧ 1 ≤ s (i + 1) ∧
        t = s - single i 1 - single (i + 1) 1 + single (i + 2) 1 := by
  constructor
  · intro h
    cases h with
    | ones r =>
      refine Or.inl ⟨by fs_omega, ?_⟩
      ext j; fs_omega
    | consec r i hi =>
      refine Or.inr ⟨i, hi, by fs_omega, by fs_omega, ?_⟩
      ext j; fs_omega
  · rintro (⟨h, rfl⟩ | ⟨i, hi, h1, h2, rfl⟩)
    exacts [combine_ones h, combine_consec hi h1 h2]

/-- The splitting moves available in `s`, in terms of the counts. -/
theorem split_iff {s t : State} :
    Split s t ↔ (2 ≤ s 2 ∧ t = s - single 2 2 + single 1 1 + single 3 1) ∨
      ∃ i, 1 ≤ i ∧ 2 ≤ s (i + 2) ∧ t = s - single (i + 2) 2 + single i 1 + single (i + 3) 1 := by
  constructor
  · intro h
    cases h with
    | twos r =>
      refine Or.inl ⟨by fs_omega, ?_⟩
      ext j; fs_omega
    | general r i hi =>
      refine Or.inr ⟨i, hi, by fs_omega, ?_⟩
      ext j; fs_omega
  · rintro (⟨h, rfl⟩ | ⟨i, hi, h, rfl⟩)
    exacts [split_twos h, split_general hi h]

/-! ## States with no move -/

theorem Terminal.le_one {s : State} (h : Terminal s) (h0 : s 0 = 0) (i : ℕ) : s i ≤ 1 := by
  by_contra hc
  have hc : 2 ≤ s i := by omega
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | hi
  · omega
  · exact h _ (Or.inl (combine_ones hc))
  · exact h _ (Or.inr (split_twos hc))
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
    exact h _ (Or.inr (split_general (by omega) hc))

theorem Terminal.not_adjacent {s : State} (h : Terminal s) {i : ℕ} (hi : 1 ≤ i)
    (h1 : 1 ≤ s i) : s (i + 1) = 0 := by
  by_contra hc
  exact h _ (Or.inl (combine_consec hi h1 (Nat.pos_of_ne_zero hc)))

/-- The positions of a state in the Fibonacci base of `HarmonicCollapse.lean`: a copy of the
paper's `Fᵢ = Nat.fib (i + 1)` sits at position `i + 1`. -/
def positions (s : State) : Finset ℕ := s.support.image (· + 1)

theorem mem_positions {s : State} {k : ℕ} : k ∈ positions s ↔ ∃ i, s i ≠ 0 ∧ i + 1 = k := by
  simp [positions]

open Constant.HarmonicCollapse in
/-- A state with no move, read in the Fibonacci base, is the Zeckendorf representation of its
value, and its number of terms is the number of positions. -/
theorem Terminal.zeckendorf_eq {s : State} (h : Terminal s) (h0 : s 0 = 0) :
    Nat.zeckendorf (value s) = (positions s).sort (· ≥ ·) ∧ count s = (positions s).card := by
  have hinj : Function.Injective (fun i : ℕ => i + 1) := fun a b hab => by simpa using hab
  have hone : ∀ i ∈ s.support, s i = 1 := fun i hi => by
    have := h.le_one h0 i
    have := mem_support_iff.1 hi
    omega
  have hpos : ∀ i, s i ≠ 0 → 1 ≤ i := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · exact absurd h0 hi
    · exact hi'
  have hc : Collapsed (positions s) := by
    intro k hk hk1
    obtain ⟨i, hi, rfl⟩ := mem_positions.1 hk
    obtain ⟨j, hj, hji⟩ := mem_positions.1 hk1
    obtain rfl : j = i + 1 := by omega
    exact hj (h.not_adjacent (hpos i hi) (Nat.pos_of_ne_zero hi))
  have h2 : ∀ k ∈ positions s, 2 ≤ k := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_positions.1 hk
    have := hpos i hi
    omega
  have hval : Constant.HarmonicCollapse.value (positions s) = value s := by
    unfold Constant.HarmonicCollapse.value positions value wsum Finsupp.sum
    rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
    exact Finset.sum_congr rfl fun i hi => by simp [hone i hi]
  have hcount : count s = (positions s).card := by
    unfold positions count wsum Finsupp.sum
    rw [Finset.card_image_of_injective _ hinj, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun i hi => by simp [hone i hi]
  exact ⟨hval ▸ hc.zeckendorf_value h2, hcount⟩

/-- The Zeckendorf decomposition of `n` as a state: one copy of the paper's `Fᵢ` for each `i`
such that `i + 1` occurs in `Nat.zeckendorf n` (Mathlib lists the indices `k` of the terms
`Nat.fib k`, and `Fᵢ = Nat.fib (i + 1)`). -/
def zeckState (n : ℕ) : State :=
  Finsupp.onFinset ((Nat.zeckendorf n).toFinset.image (· - 1))
    (fun j => if j + 1 ∈ Nat.zeckendorf n then 1 else 0) (by
      intro j hj
      have hj' : j + 1 ∈ Nat.zeckendorf n := by
        by_contra hc
        exact hj (by simp [hc])
      exact Finset.mem_image.2 ⟨j + 1, List.mem_toFinset.2 hj', rfl⟩)

@[simp] theorem zeckState_apply (n j : ℕ) :
    zeckState n j = if j + 1 ∈ Nat.zeckendorf n then 1 else 0 := rfl

/-- A state with no move (and nothing at index `0`) is the Zeckendorf decomposition of its
value. -/
theorem Terminal.eq_zeckState {s : State} (h : Terminal s) (h0 : s 0 = 0) :
    s = zeckState (value s) := by
  ext j
  rw [zeckState_apply, (h.zeckendorf_eq h0).1]
  have hle := h.le_one h0 j
  by_cases hj : s j = 0
  · have hmem : j + 1 ∉ (positions s).sort (· ≥ ·) := by
      intro hmem
      obtain ⟨i, hi, hij⟩ := mem_positions.1 ((Finset.mem_sort _).1 hmem)
      obtain rfl : i = j := by omega
      exact hi hj
    simp [hmem, hj]
  · have hmem : j + 1 ∈ (positions s).sort (· ≥ ·) :=
      (Finset.mem_sort _).2 (mem_positions.2 ⟨j, hj, rfl⟩)
    simp only [hmem, ite_true]
    omega

theorem start_zero (n : ℕ) : start n 0 = 0 := by simp [start]

/-- **The game ends at the Zeckendorf decomposition.**  A state reached from `n` copies of `F₁`
has no move if and only if it is the Zeckendorf decomposition of `n`. -/
theorem terminal_iff_eq_zeckState {n : ℕ} {t : State}
    (h : Relation.ReflTransGen Move (start n) t) : Terminal t ↔ t = zeckState n := by
  have key : ∀ u, Relation.ReflTransGen Move (start n) u → Terminal u → u = zeckState n := by
    intro u hu hT
    have := hT.eq_zeckState (zero_eq_of_reflTransGen hu (start_zero n))
    rwa [value_eq_of_reflTransGen hu, value_start] at this
  refine ⟨key t h, fun ht => ?_⟩
  obtain ⟨u, hu, hT⟩ := exists_terminal (start n)
  rw [ht, ← key u hu hT]
  exact hT

/-- Some sequence of moves leads from `n` copies of `F₁` to the Zeckendorf decomposition
of `n`. -/
theorem reflTransGen_start_zeckState (n : ℕ) :
    Relation.ReflTransGen Move (start n) (zeckState n) := by
  obtain ⟨u, hu, hT⟩ := exists_terminal (start n)
  rwa [(terminal_iff_eq_zeckState hu).1 hT] at hu

theorem terminal_zeckState (n : ℕ) : Terminal (zeckState n) :=
  (terminal_iff_eq_zeckState (reflTransGen_start_zeckState n)).2 rfl

@[simp] theorem value_zeckState (n : ℕ) : value (zeckState n) = n := by
  rw [value_eq_of_reflTransGen (reflTransGen_start_zeckState n), value_start]

theorem zeckState_zero (n : ℕ) : zeckState n 0 = 0 :=
  zero_eq_of_reflTransGen (reflTransGen_start_zeckState n) (start_zero n)

/-- The Zeckendorf decomposition of `n`, as a state, has `Z(n) = (Nat.zeckendorf n).length`
terms. -/
theorem count_zeckState (n : ℕ) : count (zeckState n) = (Nat.zeckendorf n).length := by
  obtain ⟨hz, hc⟩ := (terminal_zeckState n).zeckendorf_eq (zeckState_zero n)
  rw [value_zeckState] at hz
  rw [hc, hz, Finset.length_sort]

/-! ## Game lengths -/

/-- `Play L c s t`: a sequence of `L` moves from `s` to `t`, of which `c` are combining
moves. -/
inductive Play : ℕ → ℕ → State → State → Prop
  | nil (s : State) : Play 0 0 s s
  | combine {L c : ℕ} {s t u : State} : Combine s t → Play L c t u → Play (L + 1) (c + 1) s u
  | split {L c : ℕ} {s t u : State} : Split s t → Play L c t u → Play (L + 1) c s u

theorem Play.reflTransGen {L c : ℕ} {s t : State} (h : Play L c s t) :
    Relation.ReflTransGen Move s t := by
  induction h with
  | nil s => exact .refl
  | combine hstep _ ih => exact .head (Or.inl hstep) ih
  | split hstep _ ih => exact .head (Or.inr hstep) ih

/-- Every sequence of moves is a `Play` for some length and some number of combining moves. -/
theorem exists_play_of_reflTransGen {s t : State} (h : Relation.ReflTransGen Move s t) :
    ∃ L c, Play L c s t := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, 0, .nil t⟩
  | head hstep _ ih =>
    obtain ⟨L, c, hp⟩ := ih
    rcases hstep with hstep | hstep
    · exact ⟨L + 1, c + 1, .combine hstep hp⟩
    · exact ⟨L + 1, c, .split hstep hp⟩

theorem Play.combines_le {L c : ℕ} {s t : State} (h : Play L c s t) : c ≤ L := by
  induction h with
  | nil s => exact le_rfl
  | combine _ _ ih => omega
  | split _ _ ih => omega

/-- The number of terms drops by exactly the number of combining moves. -/
theorem Play.count_add {L c : ℕ} {s t : State} (h : Play L c s t) : count t + c = count s := by
  induction h with
  | nil s => rfl
  | combine hstep _ ih => have := hstep.count_succ; omega
  | split hstep _ ih => have := hstep.count_eq; omega

/-- A complete game on `n` ends at the Zeckendorf decomposition of `n`. -/
theorem Play.eq_zeckState {L c n : ℕ} {t : State} (h : Play L c (start n) t) (ht : Terminal t) :
    t = zeckState n :=
  (terminal_iff_eq_zeckState h.reflTransGen).1 ht

/-- In every complete game on `n`, the number of combining moves plus `Z(n)` is `n`. -/
theorem play_combine_count_add {L c n : ℕ} {t : State} (h : Play L c (start n) t)
    (ht : Terminal t) : c + (Nat.zeckendorf n).length = n := by
  have := h.count_add
  rw [h.eq_zeckState ht, count_zeckState, count_start] at this
  omega

/-- **Number of combining moves.**  Every complete game on `n` has exactly `n - Z(n)` combining
moves, where `Z(n)` is the number of terms of the Zeckendorf decomposition of `n`. -/
theorem play_combine_count {L c n : ℕ} {t : State} (h : Play L c (start n) t)
    (ht : Terminal t) : c = n - (Nat.zeckendorf n).length := by
  have := play_combine_count_add h ht
  omega

/-- **Lower bound.**  Every complete game on `n` has at least `n - Z(n)` moves. -/
theorem play_length_ge {L c n : ℕ} {t : State} (h : Play L c (start n) t) (ht : Terminal t) :
    n - (Nat.zeckendorf n).length ≤ L := by
  have := play_combine_count h ht
  have := h.combines_le
  omega

/-- In a state with at most one copy of each `Fᵢ`, `i ≥ 2`, that still has a move, some
combining move leads to a state of the same kind. -/
theorem exists_combine_of_simple {s : State} (hs : ∀ i, 2 ≤ i → s i ≤ 1) (hT : ¬ Terminal s) :
    ∃ t, Combine s t ∧ ∀ i, 2 ≤ i → t i ≤ 1 := by
  by_cases hadj : ∃ i, 1 ≤ i ∧ 1 ≤ s i ∧ 1 ≤ s (i + 1)
  · -- combine the adjacent pair of largest index
    have key : ∃ m, 1 ≤ m ∧ 1 ≤ s m ∧ 1 ≤ s (m + 1) ∧ s (m + 2) = 0 := by
      obtain ⟨i, hi, h1, h2⟩ := hadj
      obtain ⟨A, hAdef⟩ : ∃ A, A = s.support.filter (fun i => 1 ≤ i ∧ 1 ≤ s (i + 1)) := ⟨_, rfl⟩
      have hmemA : ∀ k, k ∈ A ↔ s k ≠ 0 ∧ 1 ≤ k ∧ 1 ≤ s (k + 1) := by
        intro k
        rw [hAdef, Finset.mem_filter, mem_support_iff]
      have hA : A.Nonempty := ⟨i, (hmemA i).2 ⟨by omega, hi, h2⟩⟩
      obtain ⟨hm, hm1, hm2⟩ := (hmemA _).1 (A.max'_mem hA)
      refine ⟨A.max' hA, hm1, Nat.pos_of_ne_zero hm, hm2, ?_⟩
      by_contra hc
      have := A.le_max' (A.max' hA + 1)
        ((hmemA _).2 ⟨by omega, by omega, Nat.pos_of_ne_zero hc⟩)
      omega
    obtain ⟨m, hm, h1, h2, h3⟩ := key
    refine ⟨_, combine_consec hm h1 h2, fun j hj => ?_⟩
    have := hs j hj
    fs_omega
  · unfold Terminal at hT
    push Not at hT
    obtain ⟨t, hc | hsp⟩ := hT
    · rcases combine_iff.1 hc with ⟨h1, rfl⟩ | ⟨i, hi, h1, h2, rfl⟩
      · have h2 : s 2 = 0 := by
          by_contra h
          exact hadj ⟨1, le_rfl, by omega, Nat.pos_of_ne_zero h⟩
        refine ⟨_, hc, fun j hj => ?_⟩
        have := hs j hj
        fs_omega
      · exact absurd ⟨i, hi, h1, h2⟩ hadj
    · rcases split_iff.1 hsp with ⟨h, rfl⟩ | ⟨i, hi, h, rfl⟩
      · have := hs 2 le_rfl
        omega
      · have := hs (i + 2) (by omega)
        omega

/-- From a state with at most one copy of each `Fᵢ`, `i ≥ 2`, some sequence of combining moves
only reaches a state with no move. -/
theorem exists_combine_play (s : State) (hs : ∀ i, 2 ≤ i → s i ≤ 1) :
    ∃ c t, Play c c s t ∧ Terminal t := by
  induction s using move_wellFounded.induction with
  | h s ih =>
    by_cases hT : Terminal s
    · exact ⟨0, s, .nil s, hT⟩
    · obtain ⟨u, hu, hus⟩ := exists_combine_of_simple hs hT
      obtain ⟨c, t, hp, ht⟩ := ih u (Or.inl hu) hus
      exact ⟨c + 1, t, .combine hu hp, ht⟩

/-- **The lower bound is attained.**  Some complete game on `n` has exactly `n - Z(n)` moves, all
of them combining moves. -/
theorem exists_shortest_play (n : ℕ) :
    ∃ t, Play (n - (Nat.zeckendorf n).length) (n - (Nat.zeckendorf n).length) (start n) t ∧
      Terminal t := by
  obtain ⟨c, t, hp, ht⟩ := exists_combine_play (start n) (fun i hi => by
    have : start n i = 0 := by
      simp only [start, single_apply]
      split_ifs <;> omega
    omega)
  have := play_combine_count hp ht
  exact ⟨t, this ▸ hp, ht⟩

end

end ZeckendorfGame
