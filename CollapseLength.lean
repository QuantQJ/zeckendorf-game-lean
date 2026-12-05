import HarmonicCollapse

/-!
# Length of a collapse sequence

`StepN k s t` says that `t` is reached from `s` by exactly `k` collapse steps `011 → 100`
(the relation `Step` of `HarmonicCollapse.lean`).

Main result:

* `collapse_length`: for a state `s` with all positions at least `2`, every sequence of collapse
  steps from `s` to a collapsed state has exactly
  `s.card - (Nat.zeckendorf (value s)).length` steps.
-/

namespace Constant.HarmonicCollapse

open Finset

/-- `StepN k s t`: the state `t` is reached from `s` in exactly `k` collapse steps. -/
inductive StepN : ℕ → Finset ℕ → Finset ℕ → Prop
  | zero (s : Finset ℕ) : StepN 0 s s
  | succ {k : ℕ} {s t u : Finset ℕ} : Step s t → StepN k t u → StepN (k + 1) s u

/-- A collapse step removes exactly one position. -/
theorem Step.card_succ {s t : Finset ℕ} (h : Step s t) : t.card + 1 = s.card := by
  obtain ⟨k, h0, h1, h2⟩ := h
  have hk1 : k + 1 ∈ s.erase k := mem_erase.2 ⟨by omega, h1⟩
  have hk2 : k + 2 ∉ (s.erase k).erase (k + 1) :=
    fun h => h2 (mem_of_mem_erase (mem_of_mem_erase h))
  have hpos : 0 < s.card := card_pos.2 ⟨k, h0⟩
  have h1' : 0 < (s.erase k).card := card_pos.2 ⟨k + 1, hk1⟩
  rw [card_insert_of_notMem hk2, card_erase_of_mem hk1, card_erase_of_mem h0]
  rw [card_erase_of_mem h0] at h1'
  omega

/-- A sequence of `k` steps is in particular a sequence of steps. -/
theorem StepN.reflTransGen {k : ℕ} {s t : Finset ℕ} (h : StepN k s t) :
    Relation.ReflTransGen Step s t := by
  induction h with
  | zero s => exact .refl
  | succ hstep _ ih => exact .head hstep ih

/-- Every sequence of steps has a length. -/
theorem exists_stepN_of_reflTransGen {s t : Finset ℕ} (h : Relation.ReflTransGen Step s t) :
    ∃ k, StepN k s t := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .zero t⟩
  | head hstep _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, .succ hstep hk⟩

theorem reflTransGen_iff_exists_stepN {s t : Finset ℕ} :
    Relation.ReflTransGen Step s t ↔ ∃ k, StepN k s t :=
  ⟨exists_stepN_of_reflTransGen, fun ⟨_, h⟩ => h.reflTransGen⟩

/-- `k` collapse steps remove exactly `k` positions. -/
theorem StepN.card_add {k : ℕ} {s t : Finset ℕ} (h : StepN k s t) : t.card + k = s.card := by
  induction h with
  | zero s => rfl
  | succ hstep _ ih => have := hstep.card_succ; omega

/-- For a collapsed state with all positions at least `2`, the Zeckendorf representation of the
value is the list of positions in decreasing order. -/
theorem Collapsed.zeckendorf_value {s : Finset ℕ} (hc : Collapsed s) (h2 : ∀ i ∈ s, 2 ≤ i) :
    Nat.zeckendorf (value s) = s.sort (· ≥ ·) := by
  have h := Nat.zeckendorf_sum_fib (hc.isZeckendorfRep h2)
  rwa [← value_eq_sum_sort] at h

/-- A collapsed state with all positions at least `2` has as many positions as the Zeckendorf
representation of its value has terms. -/
theorem Collapsed.length_zeckendorf {s : Finset ℕ} (hc : Collapsed s) (h2 : ∀ i ∈ s, 2 ≤ i) :
    (Nat.zeckendorf (value s)).length = s.card := by
  rw [hc.zeckendorf_value h2, length_sort]

/-- **Length of a collapse.**  For a state `s` with all positions at least `2`, every sequence of
collapse steps from `s` to a collapsed state has exactly
`s.card - (Nat.zeckendorf (value s)).length` steps. -/
theorem collapse_length {s t : Finset ℕ} (h2 : ∀ i ∈ s, 2 ≤ i) {k : ℕ}
    (h : StepN k s t) (ht : Collapsed t) :
    k = s.card - (Nat.zeckendorf (value s)).length := by
  have hlen := ht.length_zeckendorf (two_le_of_reflTransGen h.reflTransGen h2)
  rw [value_eq_of_reflTransGen h.reflTransGen] at hlen
  have := h.card_add
  omega

/-- A collapse sequence of that length exists. -/
theorem exists_collapse_of_length (s : Finset ℕ) (h2 : ∀ i ∈ s, 2 ≤ i) :
    ∃ t, StepN (s.card - (Nat.zeckendorf (value s)).length) s t ∧ Collapsed t := by
  obtain ⟨t, hst, ht⟩ := exists_collapsed s
  obtain ⟨k, hk⟩ := exists_stepN_of_reflTransGen hst
  have := collapse_length h2 hk ht
  exact ⟨t, this ▸ hk, ht⟩

end Constant.HarmonicCollapse
