import Mathlib

/-!
# Harmonic collapse in the Fibonacci base

A state is a finite set of positions `s : Finset ℕ`, read as a digit string with a `1` at each
position in `s`; its value is `∑ i ∈ s, Nat.fib i`.  A *collapse step* replaces the pattern
`0 1 1` at positions `k + 2, k + 1, k` by `1 0 0`.

Main results:

* `Step.value_eq`: a collapse step preserves the value.
* `exists_collapsed`: every state collapses, after finitely many steps, to a state with no
  two adjacent ones.
* `collapse_unique`: for states with all positions at least `2`, the collapsed state does not
  depend on the order of the steps; it is the Zeckendorf representation of the value.
* `PhiCollapsed.eq_of_phiValue_eq`: in base `φ`, with positions in `ℤ` and value
  `∑ i ∈ s, φ ^ i`, two collapsed states with the same value are equal.
* `existsUnique_phiCollapse`: in base `φ`, every state collapses to exactly one state.

The mathematics is classical: Zeckendorf's theorem and Bergman's base-`φ` expansions (1957).
-/

namespace Constant.HarmonicCollapse

open Finset

/-- The value of a digit set in the Fibonacci base. -/
def value (s : Finset ℕ) : ℕ := ∑ i ∈ s, Nat.fib i

/-- One collapse step: ones at positions `k` and `k + 1` and a zero at `k + 2` become a single
one at `k + 2`. -/
inductive Step : Finset ℕ → Finset ℕ → Prop
  | mk (s : Finset ℕ) (k : ℕ) (h0 : k ∈ s) (h1 : k + 1 ∈ s) (h2 : k + 2 ∉ s) :
      Step s (insert (k + 2) ((s.erase k).erase (k + 1)))

/-- A state is collapsed when it has no two adjacent ones. -/
def Collapsed (s : Finset ℕ) : Prop := ∀ k ∈ s, k + 1 ∉ s

theorem Step.value_eq {s t : Finset ℕ} (h : Step s t) : value t = value s := by
  obtain ⟨k, h0, h1, h2⟩ := h
  have hk1 : k + 1 ∈ s.erase k := mem_erase.2 ⟨by omega, h1⟩
  have hk2 : k + 2 ∉ (s.erase k).erase (k + 1) := fun h => h2 (mem_of_mem_erase (mem_of_mem_erase h))
  unfold value
  rw [sum_insert hk2, ← add_sum_erase s _ h0, ← add_sum_erase (s.erase k) _ hk1, Nat.fib_add_two]
  ring

theorem Step.card_lt {s t : Finset ℕ} (h : Step s t) : t.card < s.card := by
  obtain ⟨k, h0, h1, h2⟩ := h
  have hk1 : k + 1 ∈ s.erase k := mem_erase.2 ⟨by omega, h1⟩
  have hk2 : k + 2 ∉ (s.erase k).erase (k + 1) := fun h => h2 (mem_of_mem_erase (mem_of_mem_erase h))
  have hpos : 0 < s.card := card_pos.2 ⟨k, h0⟩
  have h1' : 0 < (s.erase k).card := card_pos.2 ⟨k + 1, hk1⟩
  rw [card_insert_of_notMem hk2, card_erase_of_mem hk1, card_erase_of_mem h0]
  rw [card_erase_of_mem h0] at h1'
  omega

theorem Step.two_le {s t : Finset ℕ} (h : Step s t) (hs : ∀ i ∈ s, 2 ≤ i) : ∀ i ∈ t, 2 ≤ i := by
  obtain ⟨k, h0, h1, h2⟩ := h
  intro i hi
  rcases mem_insert.1 hi with rfl | hi
  · omega
  · exact hs i (mem_of_mem_erase (mem_of_mem_erase hi))

/-- A state that is not collapsed admits a collapse step. -/
theorem exists_step_of_not_collapsed {s : Finset ℕ} (h : ¬ Collapsed s) : ∃ t, Step s t := by
  unfold Collapsed at h
  push Not at h
  obtain ⟨k, hk, hk1⟩ := h
  -- take the largest `k` with `k, k + 1 ∈ s`
  let A := s.filter (fun k => k + 1 ∈ s)
  have hA : A.Nonempty := ⟨k, mem_filter.2 ⟨hk, hk1⟩⟩
  obtain ⟨hm, hm1⟩ := mem_filter.1 (A.max'_mem hA)
  refine ⟨_, Step.mk s (A.max' hA) hm hm1 fun h2 => ?_⟩
  have : A.max' hA + 1 ≤ A.max' hA := A.le_max' _ (mem_filter.2 ⟨hm1, h2⟩)
  omega

/-- A collapsed state admits no collapse step. -/
theorem Collapsed.not_step {s t : Finset ℕ} (hs : Collapsed s) : ¬ Step s t := by
  rintro ⟨k, h0, h1, h2⟩
  exact hs k h0 h1

/-- Every state reaches a collapsed state after finitely many collapse steps. -/
theorem exists_collapsed (s : Finset ℕ) : ∃ t, Relation.ReflTransGen Step s t ∧ Collapsed t := by
  induction' hn : s.card using Nat.strong_induction_on with n ih generalizing s
  by_cases hc : Collapsed s
  · exact ⟨s, .refl, hc⟩
  · obtain ⟨u, hu⟩ := exists_step_of_not_collapsed hc
    obtain ⟨t, hut, ht⟩ := ih u.card (hn ▸ hu.card_lt) u rfl
    exact ⟨t, .head hu hut, ht⟩

theorem value_eq_of_reflTransGen {s t : Finset ℕ} (h : Relation.ReflTransGen Step s t) :
    value t = value s := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => rw [hstep.value_eq, ih]

theorem two_le_of_reflTransGen {s t : Finset ℕ} (h : Relation.ReflTransGen Step s t)
    (hs : ∀ i ∈ s, 2 ≤ i) : ∀ i ∈ t, 2 ≤ i := by
  induction h with
  | refl => exact hs
  | tail _ hstep ih => exact hstep.two_le ih

/-- A collapsed state with all positions at least `2`, listed in decreasing order, is a
Zeckendorf representation. -/
theorem Collapsed.isZeckendorfRep {s : Finset ℕ} (hc : Collapsed s) (h2 : ∀ i ∈ s, 2 ≤ i) :
    (s.sort (· ≥ ·)).IsZeckendorfRep := by
  unfold List.IsZeckendorfRep
  apply List.Pairwise.isChain
  rw [List.pairwise_append]
  refine ⟨?_, by simp, ?_⟩
  · have hsorted := (s.sortedGT_sort).pairwise
    refine hsorted.imp_of_mem ?_
    intro a b ha hb hab
    have ha' : a ∈ s := (mem_sort _).1 ha
    have hb' : b ∈ s := (mem_sort _).1 hb
    have : b + 1 ≠ a := fun h => hc b hb' (h ▸ ha')
    omega
  · intro a ha b hb
    have ha' : a ∈ s := (mem_sort _).1 ha
    simp only [List.mem_singleton] at hb
    subst hb
    simpa using h2 a ha'

theorem value_eq_sum_sort (s : Finset ℕ) : value s = ((s.sort (· ≥ ·)).map Nat.fib).sum := by
  unfold value
  rw [← List.sum_toFinset _ (sort_nodup _ _), sort_toFinset]

/-- A collapsed state with all positions at least `2` is the Zeckendorf representation of its
value. -/
theorem Collapsed.eq_zeckendorf {s : Finset ℕ} (hc : Collapsed s) (h2 : ∀ i ∈ s, 2 ≤ i) :
    s = (Nat.zeckendorf (value s)).toFinset := by
  have h := Nat.zeckendorf_sum_fib (hc.isZeckendorfRep h2)
  rw [← value_eq_sum_sort] at h
  rw [h, sort_toFinset]

/-- **Harmonic collapse.**  Starting from any state with all positions at least `2`, every
maximal sequence of collapse steps ends in the same state: the Zeckendorf representation of the
value of the starting state. -/
theorem collapse_eq_zeckendorf {s t : Finset ℕ} (h2 : ∀ i ∈ s, 2 ≤ i)
    (h : Relation.ReflTransGen Step s t) (ht : Collapsed t) :
    t = (Nat.zeckendorf (value s)).toFinset := by
  rw [← value_eq_of_reflTransGen h]
  exact ht.eq_zeckendorf (two_le_of_reflTransGen h h2)

/-- The collapsed state does not depend on the order of the collapse steps. -/
theorem collapse_unique {s t₁ t₂ : Finset ℕ} (h2 : ∀ i ∈ s, 2 ≤ i)
    (h₁ : Relation.ReflTransGen Step s t₁) (c₁ : Collapsed t₁)
    (h₂ : Relation.ReflTransGen Step s t₂) (c₂ : Collapsed t₂) : t₁ = t₂ := by
  rw [collapse_eq_zeckendorf h2 h₁ c₁, collapse_eq_zeckendorf h2 h₂ c₂]

/-- Existence and uniqueness together. -/
theorem existsUnique_collapse (s : Finset ℕ) (h2 : ∀ i ∈ s, 2 ≤ i) :
    ∃! t, Relation.ReflTransGen Step s t ∧ Collapsed t := by
  obtain ⟨t, ht, hc⟩ := exists_collapsed s
  exact ⟨t, ⟨ht, hc⟩, fun u ⟨hu, hcu⟩ => collapse_unique h2 hu hcu ht hc⟩

/-! ## Base `φ`

The same rule on digit strings in base `φ`, with positions in `ℤ`: the value is
`∑ i ∈ s, φ ^ i`, and `φ ^ (k + 2) = φ ^ (k + 1) + φ ^ k` makes a collapse step value-preserving.
-/

open Real

/-- The value of a digit set in base `φ`. -/
noncomputable def phiValue (s : Finset ℤ) : ℝ := ∑ i ∈ s, goldenRatio ^ i

/-- One collapse step in base `φ`. -/
inductive PhiStep : Finset ℤ → Finset ℤ → Prop
  | mk (s : Finset ℤ) (k : ℤ) (h0 : k ∈ s) (h1 : k + 1 ∈ s) (h2 : k + 2 ∉ s) :
      PhiStep s (insert (k + 2) ((s.erase k).erase (k + 1)))

/-- A base-`φ` state is collapsed when it has no two adjacent ones. -/
def PhiCollapsed (s : Finset ℤ) : Prop := ∀ k ∈ s, k + 1 ∉ s

theorem PhiStep.value_eq {s t : Finset ℤ} (h : PhiStep s t) : phiValue t = phiValue s := by
  obtain ⟨k, h0, h1, h2⟩ := h
  have hk1 : k + 1 ∈ s.erase k := mem_erase.2 ⟨by omega, h1⟩
  have hk2 : k + 2 ∉ (s.erase k).erase (k + 1) := fun h => h2 (mem_of_mem_erase (mem_of_mem_erase h))
  have hφ : (goldenRatio : ℝ) ≠ 0 := goldenRatio_ne_zero
  unfold phiValue
  rw [sum_insert hk2, ← add_sum_erase s _ h0, ← add_sum_erase (s.erase k) _ hk1,
    zpow_add₀ hφ, zpow_add₀ hφ, zpow_two, zpow_one, ← sq, goldenRatio_sq]
  ring

theorem PhiStep.card_lt {s t : Finset ℤ} (h : PhiStep s t) : t.card < s.card := by
  obtain ⟨k, h0, h1, h2⟩ := h
  have hk1 : k + 1 ∈ s.erase k := mem_erase.2 ⟨by omega, h1⟩
  have hk2 : k + 2 ∉ (s.erase k).erase (k + 1) := fun h => h2 (mem_of_mem_erase (mem_of_mem_erase h))
  have h1' : 0 < (s.erase k).card := card_pos.2 ⟨k + 1, hk1⟩
  rw [card_insert_of_notMem hk2, card_erase_of_mem hk1, card_erase_of_mem h0]
  rw [card_erase_of_mem h0] at h1'
  omega

theorem exists_phiStep_of_not_collapsed {s : Finset ℤ} (h : ¬ PhiCollapsed s) :
    ∃ t, PhiStep s t := by
  unfold PhiCollapsed at h
  push Not at h
  obtain ⟨k, hk, hk1⟩ := h
  let A := s.filter (fun k => k + 1 ∈ s)
  have hA : A.Nonempty := ⟨k, mem_filter.2 ⟨hk, hk1⟩⟩
  obtain ⟨hm, hm1⟩ := mem_filter.1 (A.max'_mem hA)
  refine ⟨_, PhiStep.mk s (A.max' hA) hm hm1 fun h2 => ?_⟩
  have e : A.max' hA + 1 + 1 = A.max' hA + 2 := by ring
  have : A.max' hA + 1 ≤ A.max' hA := A.le_max' _ (mem_filter.2 ⟨hm1, e ▸ h2⟩)
  omega

/-- Every base-`φ` state reaches a collapsed state after finitely many collapse steps. -/
theorem exists_phiCollapsed (s : Finset ℤ) :
    ∃ t, Relation.ReflTransGen PhiStep s t ∧ PhiCollapsed t := by
  induction' hn : s.card using Nat.strong_induction_on with n ih generalizing s
  by_cases hc : PhiCollapsed s
  · exact ⟨s, .refl, hc⟩
  · obtain ⟨u, hu⟩ := exists_phiStep_of_not_collapsed hc
    obtain ⟨t, hut, ht⟩ := ih u.card (hn ▸ hu.card_lt) u rfl
    exact ⟨t, .head hu hut, ht⟩

theorem phiValue_eq_of_reflTransGen {s t : Finset ℤ} (h : Relation.ReflTransGen PhiStep s t) :
    phiValue t = phiValue s := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => rw [hstep.value_eq, ih]

/-- `a φ + b = c φ + d` with natural coefficients forces `a = c`. -/
theorem coeff_eq_of_phi_combination {a b c d : ℕ}
    (h : (a : ℝ) * goldenRatio + b = c * goldenRatio + d) : a = c := by
  by_contra hne
  have hne' : ((a : ℝ) - c) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
  have hφ : goldenRatio = ((d : ℝ) - b) / ((a : ℝ) - c) := by
    rw [eq_div_iff hne']
    linarith
  exact goldenRatio_irrational ⟨((d : ℚ) - b) / ((a : ℚ) - c), by rw [hφ]; push_cast; rfl⟩

/-- **Uniqueness in base `φ`.**  Two collapsed states with the same base-`φ` value are equal. -/
theorem PhiCollapsed.eq_of_phiValue_eq {s t : Finset ℤ} (hs : PhiCollapsed s)
    (ht : PhiCollapsed t) (h : phiValue s = phiValue t) : s = t := by
  classical
  -- shift every position into `[2, ∞)`
  let m : ℕ := (s ∪ t).sup Int.natAbs + 2
  let f : ℤ → ℕ := fun i => (i + m).toNat
  have hf : ∀ i ∈ s ∪ t, ((f i : ℕ) : ℤ) = i + m ∧ 2 ≤ f i := by
    intro i hi
    have hle : i.natAbs ≤ (s ∪ t).sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hi
    have h0 : (0 : ℤ) ≤ i + m := by omega
    have e : ((f i : ℕ) : ℤ) = i + m := Int.toNat_of_nonneg h0
    refine ⟨e, ?_⟩
    have : (2 : ℤ) ≤ i + m := by omega
    omega
  have hinj : ∀ i ∈ s ∪ t, ∀ j ∈ s ∪ t, f i = f j → i = j := by
    intro i hi j hj hij
    have h1 := (hf i hi).1
    have h2 := (hf j hj).1
    omega
  -- the base-φ value in terms of Fibonacci sums
  have key : ∀ u : Finset ℤ, u ⊆ s ∪ t →
      phiValue u * goldenRatio ^ (m : ℤ) =
        ((∑ i ∈ u, Nat.fib (f i) : ℕ) : ℝ) * goldenRatio + (∑ i ∈ u, Nat.fib (f i - 1) : ℕ) := by
    intro u hu
    unfold phiValue
    rw [sum_mul]
    push_cast
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨h1, h2⟩ := hf i (hu hi)
    rw [← zpow_add₀ goldenRatio_ne_zero, ← h1, zpow_natCast]
    obtain ⟨n, hn⟩ : ∃ n, f i = n + 1 := ⟨f i - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel, ← goldenRatio_mul_fib_succ_add_fib]
    ring
  have hA : ∑ i ∈ s, Nat.fib (f i) = ∑ i ∈ t, Nat.fib (f i) := by
    apply coeff_eq_of_phi_combination
    rw [← key s subset_union_left, ← key t subset_union_right, h]
  -- pass to the images, which are collapsed Fibonacci-base states
  have himg : ∀ u : Finset ℤ, u ⊆ s ∪ t → PhiCollapsed u →
      value (u.image f) = ∑ i ∈ u, Nat.fib (f i) ∧ Collapsed (u.image f) ∧
        ∀ i ∈ u.image f, 2 ≤ i := by
    intro u hu hc
    refine ⟨?_, ?_, ?_⟩
    · unfold value
      exact sum_image fun i hi j hj hij => hinj i (hu hi) j (hu hj) hij
    · intro k hk hk1
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
      obtain ⟨j, hj, hji⟩ := mem_image.1 hk1
      have h1 := (hf i (hu hi)).1
      have h2 := (hf j (hu hj)).1
      have : j = i + 1 := by omega
      exact hc i hi (this ▸ hj)
    · intro k hk
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
      exact (hf i (hu hi)).2
  obtain ⟨vs, cs, ps⟩ := himg s subset_union_left hs
  obtain ⟨vt, ct, pt⟩ := himg t subset_union_right ht
  have himage : s.image f = t.image f := by
    rw [cs.eq_zeckendorf ps, ct.eq_zeckendorf pt, vs, vt, hA]
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, hji⟩ := mem_image.1 (himage ▸ mem_image_of_mem f hi)
    rw [← hinj j (mem_union_right _ hj) i (mem_union_left _ hi) hji]
    exact hj
  · intro hi
    obtain ⟨j, hj, hji⟩ := mem_image.1 (himage ▸ mem_image_of_mem f hi)
    rw [← hinj j (mem_union_left _ hj) i (mem_union_right _ hi) hji]
    exact hj

/-- **Base-`φ` harmonic collapse.**  From any finite digit string in base `φ`, every maximal
sequence of collapse steps `011 → 100` ends in the same string, and that string has the same
value and no two adjacent ones. -/
theorem existsUnique_phiCollapse (s : Finset ℤ) :
    ∃! t, Relation.ReflTransGen PhiStep s t ∧ PhiCollapsed t := by
  obtain ⟨t, ht, hc⟩ := exists_phiCollapsed s
  refine ⟨t, ⟨ht, hc⟩, fun u ⟨hu, hcu⟩ => hcu.eq_of_phiValue_eq hc ?_⟩
  rw [phiValue_eq_of_reflTransGen hu, phiValue_eq_of_reflTransGen ht]

end Constant.HarmonicCollapse

section Audit
open Constant.HarmonicCollapse
#print axioms existsUnique_collapse
#print axioms collapse_eq_zeckendorf
#print axioms existsUnique_phiCollapse
#print axioms PhiCollapsed.eq_of_phiValue_eq
end Audit
