# zeckendorf-game-lean

Lean 4 / Mathlib formalization of the two-player Zeckendorf game of Baird-Smith, Epstein, Flint and
Miller ([arXiv:1809.04881](https://arxiv.org/abs/1809.04881)) and of the collapse rule `011 → 100`
on digit strings in the Fibonacci base and in base φ.

The repository has two parts: the game and the collapse rule, which are the subject of the paper
below, and the base-φ encoding of the non-negative elements of ℤ[φ] (section
[Base-φ encodings of ℤ[φ]](#base-φ-encodings-of-ℤφ)), which is not in the paper.

## Checking the claims

`Statements.lean` imports only Mathlib. It contains the definitions (collapse step, game state,
move, terminal state, play, winning and losing states, base-φ value, …) and one `def Name : Prop`
for each theorem claimed here, with a docstring that gives the statement in words and names the
proof. It contains no proofs of theorems and does not import any proof file, so it can be read on
its own to see what is claimed.

`Verify.lean` imports `Statements.lean` and the proof files. It first proves that each definition
of `Statements.lean` agrees with the definition used in the proof files (by `rfl` where the two
are the same expression, by induction for the inductive relations), and then proves
`theorem name : Statements.Name` for every statement, each followed by `#print axioms name`.

There are 39 statements; all 39 are proved in `Verify.lean`, with no hypotheses other than those
written in the statements themselves.

## Paper

`paper/zeckendorf_game.pdf` — James Campbell Ross Stuart Kerr, *The Zeckendorf game in Lean: termination, game length,
and the second player's win*, Zenodo, 2026, [doi:10.5281/zenodo.24875611](https://doi.org/10.5281/zenodo.24875611).

| Statement in the paper | Lean theorem |
|---|---|
| Theorem 1(a), a collapse step preserves the value | `Constant.HarmonicCollapse.Step.value_eq` |
| Theorem 1(b), every state reaches a collapsed state | `Constant.HarmonicCollapse.exists_collapsed` |
| Theorem 1(c), the collapsed state is the Zeckendorf representation of the value | `Constant.HarmonicCollapse.collapse_eq_zeckendorf`, `collapse_unique`, `existsUnique_collapse` |
| Theorem 1(d), a collapse has exactly `s.card - Z(value s)` steps | `Constant.HarmonicCollapse.collapse_length`, `exists_collapse_of_length` |
| Remark 2, base φ | `Constant.HarmonicCollapse.PhiStep.value_eq`, `PhiCollapsed.eq_of_phiValue_eq`, `existsUnique_phiCollapse` |
| Theorem 3(a), a move preserves the sum of the list | `ZeckendorfGame.Move.value_eq` |
| Theorem 3(b), a move lowers the potential | `ZeckendorfGame.Move.potential_lt` |
| Theorem 3(c), every game terminates | `ZeckendorfGame.move_wellFounded`, `no_infinite_play`, `exists_terminal` |
| Theorem 4, the terminal state is the Zeckendorf decomposition | `ZeckendorfGame.Terminal.eq_zeckState`, `terminal_iff_eq_zeckState`, `value_zeckState`, `count_zeckState` |
| Theorem 5(a), every complete game on `n` has `n - Z(n)` combining moves | `ZeckendorfGame.play_combine_count` |
| Theorem 5(b), every complete game on `n` has at least `n - Z(n)` moves | `ZeckendorfGame.play_length_ge` |
| Theorem 5(c), some complete game on `n` has `n - Z(n)` moves | `ZeckendorfGame.exists_shortest_play` |
| Lemma 7, from every state exactly one player has a winning strategy | `ZeckendorfGame.wins_or_loses`, `not_wins_of_loses` |
| Lemma 9, the moves from a state with terms among `F₁, …, F₅` | `ZeckendorfGame.move_st_iff` |
| Theorem 8, Player 2 wins for all `n > 2` | `ZeckendorfGame.player_two_wins` (`loses_st_of_nine_le` for `n ≥ 9`, `loses_st_small` for `3 ≤ n ≤ 8`) |
| Theorem 8, Player 1 wins for `n = 2` | `ZeckendorfGame.player_one_wins_two` |

`Z(n)` is `(Nat.zeckendorf n).length`, with Mathlib's `Nat.zeckendorf`. The paper's Fibonacci numbers
`F₁ = 1, F₂ = 2, Fᵢ₊₁ = Fᵢ + Fᵢ₋₁` are `Fᵢ = Nat.fib (i + 1)`. The main statement is

```lean
theorem player_two_wins (n : ℕ) (hn : 2 < n) : Loses (start n)
```

where `start n` is the list of `n` copies of `F₁` and `Loses s` says that the player about to move
from `s` loses against best play.

The theorems above depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`;
`Verify.lean` and `AxiomCheck.lean` print the axioms of each of them. The finite cases
`3 ≤ n ≤ 8` are proved by `decide`, that is, by evaluation in the Lean kernel.

Each row of the table has a statement in `Statements.lean` (Parts 1 to 3), named after the Lean
theorem: `Step.value_eq` is `Statements.StepValueEq`, `player_two_wins` is
`Statements.PlayerTwoWins`, and so on.

## Base-φ encodings of ℤ[φ]

`BergmanZPhi.lean` and `BergmanZPhiAdd.lean` treat the numbers `a + b φ` with `a`, `b` integers
(Bergman's base-φ representation, 1957). A digit set is a finite set `s` of integer positions,
its value is `phiValue s = ∑ i ∈ s, φ ^ i`, and it is collapsed (`PhiCollapsed s`) when it has
no two adjacent positions. All names are in the namespace `Constant.HarmonicCollapse`.

| Statement | `Statements.lean` | Lean theorem |
|---|---|---|
| B1. For integers `a`, `b` with `0 ≤ a + b φ` there is a collapsed digit set of value `a + b φ` | `ExistsCollapsedEncodingInt` | `exists_collapsed_encoding_int` |
| B2. For integers `a`, `b` with `0 ≤ a + b φ` there is exactly one collapsed digit set of value `a + b φ` | `ExistsUniqueEncodingInt` | `existsUnique_encoding_int` |
| B3. The value of every digit set is `a + b φ` for some integers `a`, `b`, and is non-negative | `PhiValueEqInt` | `phiValue_eq_int` |
| B3. `a + b φ` determines the integers `a` and `b` | `IntCoeffUnique` | `int_coeff_unique` |
| B3. A real number is the value of a digit set if and only if it is non-negative and of the form `a + b φ` | `EncodableIff` | `encodable_iff` |
| B3. There is a bijection between collapsed digit sets and pairs `(a, b)` of integers with `0 ≤ a + b φ`, under which `s` corresponds to `(a, b)` exactly when `phiValue s = a + b φ` | `CollapsedEquivZPhiNonneg` | `collapsedEquivZPhiNonneg`, `collapsedEquivZPhiNonneg_eq_iff` |
| B4. The value of the digit multiset `s + t` is `phiValue s + phiValue t` | `DigitsAddSum` | `digits_add_sum` |
| B4. For collapsed `s`, `t`, `u` with pairs `(a, b)`, `(c, d)`, `(e, f)`: `(e, f) = (a + c, b + d)` if and only if the value of `u` is the value of the digit multiset `s + t` | `AddIff` | `collapsedEquivZPhiNonneg_add_iff` |
| B4. For collapsed `s`, `t` with pairs `(a, b)`, `(c, d)` there is exactly one collapsed digit set with pair `(a + c, b + d)` | `ExistsUniqueAdd` | `existsUnique_collapsedEquivZPhiNonneg_add` |
| B4. If moreover `s` and `t` are disjoint: `(e, f) = (a + c, b + d)` if and only if `u` is reached from `s ∪ t` by collapse steps `011 → 100` | `AddIffOfDisjoint` | `collapsedEquivZPhiNonneg_add_iff_of_disjoint` |

In the proof files the pair of a collapsed digit set is given by the equivalence
`collapsedEquivZPhiNonneg`, which is defined with `Classical.choice`. `Statements.lean` does not
use it: the three statements `AddIff`, `ExistsUniqueAdd`, `AddIffOfDisjoint` quantify over
integers `a`, `b` with `phiValue s = a + b φ` (which are unique by `IntCoeffUnique`), and
`Verify.lean` derives them from the theorems of the proof files.

What is not done: there is no rewriting relation on digit multisets (digits `≥ 2`), so for
overlapping `s`, `t` the sum is characterised through values and not through rewriting steps; no
ring structure is put on the pairs, and multiplication is not treated.

The uniqueness part (two collapsed digit sets with the same value are equal) is
`PhiCollapsed.eq_of_phiValue_eq` of `HarmonicCollapse.lean`; atlas-lean has a base-φ uniqueness
lemma, `bergman_eq_of_value_eq` (see Related formalizations).

## Files

- `HarmonicCollapse.lean`: the collapse rule `011 → 100` on finite sets of positions, in the
  Fibonacci base (positions in `ℕ`, value `∑ i ∈ s, Nat.fib i`) and in base φ (positions in `ℤ`,
  value `∑ i ∈ s, φ ^ i`); existence and uniqueness of the collapsed state.
- `CollapseLength.lean`: the number of steps of a collapse in the Fibonacci base.
- `ZeckendorfGame.lean`: the game on states `ℕ →₀ ℕ`; value invariance, termination, the terminal
  state, the number of combining moves, the shortest game.
- `ZeckendorfWinner.lean`: winning and losing states; the second player's win.
- `HarmonicEncoding.lean`: every finite combination of powers of φ with natural-number
  multiplicities has exactly one collapsed base-φ encoding.
- `BergmanZPhi.lean`: existence and uniqueness of the collapsed encoding of `a + b φ ≥ 0` with
  `a`, `b` integers; the equivalence between collapsed digit sets and pairs `(a, b)`.
- `BergmanZPhiAdd.lean`: addition of pairs in terms of collapsed digit sets.
- `Statements.lean`: the definitions and the statements, with Mathlib as only import.
- `Verify.lean`: the bridges between the definitions of `Statements.lean` and those of the proof
  files, a proof of every statement, and `#print axioms` for each.
- `AxiomCheck.lean`: `#print axioms` for the theorems in the table of the paper.

## Build

Lean `v4.35.0` and Mathlib `v4.35.0` (see `lean-toolchain` and `lake-manifest.json`).

```bash
lake exe cache get
lake build
lake env lean Verify.lean
```

`lake build` builds all the proof files, `Statements` and `Verify`. The only dependency is
Mathlib (with the packages Mathlib itself depends on).

## Build record

`verification/build.log` is the output of `lake build` from an empty build directory,
`verification/axioms.txt` the output of `Verify.lean` (one `#print axioms` line per statement),
and `verification/grep.txt` the search of the Lean files for `sorry`, `admit`, `native_decide`
and `axiom`. They were produced by `verification/check.sh` with Lean 4.35.0 and Mathlib at
revision `56a005855ea17e0b0958f73ec801ae140b0a1679`.

## Related formalizations

- Mathlib, `Mathlib/Data/Nat/Fib/Zeckendorf.lean`: Zeckendorf's theorem (`Nat.zeckendorf`,
  `Nat.zeckendorf_sum_fib`), used here for the uniqueness of the collapsed state.
- [google-deepmind/formal-papers-2025](https://github.com/google-deepmind/formal-papers-2025),
  folder `arxiv/2508.20222`: Lean 4 formalization of *The Ordered Zeckendorf Game*
  (Bortnovskyi, Lucas, Miller, Vranesko, Watson, White, arXiv:2508.20222); its module
  `ClassicalGame.lean` contains the definition of the classical game on multisets, its terminal
  states and the shortest game length `n - Z(n)`.
- [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), file
  `PaperLib/Combinatorics/ImpartialGame/ZeckendorfGame.lean` (first committed 4 December 2026):
  Lean 4 formalization of the classical game on `ℕ →₀ ℕ`, with termination
  (`zeckendorfDigraph_wellFounded_flip`), the terminal position
  (`zeckendorfDigraph_isSink_iff_eq_zeckendorfBoard`,
  `zeckendorfDigraph_terminal_eq_zeckendorfBoard`) and the winner theorem of Baird-Smith,
  Epstein, Flint and Miller (`zeckendorfDigraph_single_zero_isPPosition_iff`). These three
  results are also proved here, independently.
- [facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean): Lean 4
  formalization of the accelerated Zeckendorf game
  (`MathlibExt/Combinatorics/AcceleratedZeckendorfGame.lean`) and the base-φ uniqueness lemma
  `bergman_eq_of_value_eq` (`MathlibExt/NumberTheory/Digits/BasePhiRepresentations.lean`).
- E. Needham, *A Lean 4 formalisation of unity-fusion, its normal form, and its ideal lattice*,
  Zenodo, [10.5281/zenodo.24730052](https://doi.org/10.5281/zenodo.24730052): termination,
  confluence and the unique normal form of a family of set-based fusion rules for `s`-bonacci
  sequences.
- P. Letouzey, [hofstadter_g](https://github.com/letouzey/hofstadter_g) (Coq), file `Fib.v`:
  Zeckendorf's theorem and a normalisation function on lists of ranks.

## Feedback

- If you know an earlier statement, proof or formalization of a result here, please [open an issue](https://github.com/QuantQJ/zeckendorf-game-lean/issues/new) with the reference.
- Reports of an error, a gap in a proof, or a statement that does not say what this README claims are welcome the same way.

## License

Lean sources: Apache-2.0. Credits are listed in `NOTICE`.
Paper (`paper/`): CC BY 4.0.
