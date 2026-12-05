# zeckendorf-game-lean

Lean 4 / Mathlib formalization of the two-player Zeckendorf game of Baird-Smith, Epstein, Flint and
Miller ([arXiv:1809.04881](https://arxiv.org/abs/1809.04881)) and of the collapse rule `011 → 100`
on digit strings in the Fibonacci base and in base φ.

## Paper

`paper/zeckendorf_game.pdf` — J. C. Kerr, *The Zeckendorf game in Lean: termination, game length,
and the second player's win*.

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
`AxiomCheck.lean` prints the axioms of each of them. The finite cases `3 ≤ n ≤ 8` are proved by
`decide`, that is, by evaluation in the Lean kernel.

## Files

- `HarmonicCollapse.lean`: the collapse rule `011 → 100` on finite sets of positions, in the
  Fibonacci base (positions in `ℕ`, value `∑ i ∈ s, Nat.fib i`) and in base φ (positions in `ℤ`,
  value `∑ i ∈ s, φ ^ i`); existence and uniqueness of the collapsed state.
- `CollapseLength.lean`: the number of steps of a collapse in the Fibonacci base.
- `ZeckendorfGame.lean`: the game on states `ℕ →₀ ℕ`; value invariance, termination, the terminal
  state, the number of combining moves, the shortest game.
- `ZeckendorfWinner.lean`: winning and losing states; the second player's win.
- `AxiomCheck.lean`: `#print axioms` for the theorems in the table.

## Build

Lean `v4.35.0` and Mathlib `v4.35.0` (see `lean-toolchain` and `lake-manifest.json`).

```bash
lake exe cache get
lake build
lake env lean AxiomCheck.lean
```

## Build record

`verification/build.log` is the compiler output for the four files and `verification/axioms.txt`
the output of `AxiomCheck.lean`. Both were produced by `verification/check.sh`, which compiles each
file with `lean` 4.35.0 against a prebuilt Mathlib at revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

## Related formalizations

- Mathlib, `Mathlib/Data/Nat/Fib/Zeckendorf.lean`: Zeckendorf's theorem (`Nat.zeckendorf`,
  `Nat.zeckendorf_sum_fib`), used here for the uniqueness of the collapsed state.
- [google-deepmind/formal-papers-2025](https://github.com/google-deepmind/formal-papers-2025),
  folder `arxiv/2508.20222`: Lean 4 formalization of *The Ordered Zeckendorf Game*
  (Bortnovskyi, Lucas, Miller, Vranesko, Watson, White, arXiv:2508.20222); its module
  `ClassicalGame.lean` contains the definition of the classical game on multisets, its terminal
  states and the shortest game length `n - Z(n)`.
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

## License

Lean sources: Apache-2.0. Credits are listed in `NOTICE`.
Paper (`paper/`): CC BY 4.0.
