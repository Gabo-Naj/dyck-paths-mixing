# dyck-paths-mixing

A Lean 4 certificate (built on mathlib) for the paper

> G. Najmias, P. Tetali, *The Mixing Time of the (lazy) Random Transposition Chain on Dyck Paths*.

The development starts from the chain itself: an explicit rational transition matrix on
Dyck words.

## What is certified

**The whole paper is certified.** The main results are restated in full in
[`Dyckcert/Main.lean`](Dyckcert/Main.lean). Every other labelled result (lemmas, propositions,
displayed equations) is mapped to its Lean theorem in [`INDEX.md`](INDEX.md).

| Paper | Lean theorem (`DyckCert.Paper.…`) |
|---|---|
| Theorem 1.1: `t_mix(1/4) ≤ C·n·log(en)` | `thm_main_upper` |
| Theorem 1.1: `t_mix(1/4) > (1/2 − ε)·n·log n` for large `n` | `thm_main_lower` |
| Theorem 1.1: the same two bounds for every fixed `ε′ ∈ (0,1)` | `thm_main_upper_all_eps`, `thm_main_lower_all_eps` |
| The uniform measure is stationary | `stationary` |
| Proposition `prop:lower`: from `UⁿDⁿ`, TV → 1 at time `⌊(1/2 − ε) n log n⌋` | `prop_lower` |
| Theorem `thm:gapintro`: `(n+6)/3 ≤ gap(L_n) ≤ n` for `n ≥ 3`, and `gap(L_2) = 2` | `thm_gap` |
| `gap(L_n) ≥ n/3` for every `n ≥ 2` | `thm_gap_n3` |
| The relaxation time of `P_n` is of order exactly `n` (`2n−1 ≤ t_rel ≤ 3(2n−1)`) | `thm_gap_relaxation` |
| Appendix A: the simpler bound `gap(L_n) ≥ n/12` | `thm_gap_n12` |
| Proposition `prop:gapupper`: `L_n ψ = n ψ` | `prop_gapupper` |
| Concluding remark (2): `gap(L_n) = min{n, gap(N_{0,n−1})}` | `remark_gap_identity` |
| Concluding remark (2): the conjecture is equivalent to `gap(N_{0,m}) ≥ m+1` for all `m` | `remark_conjecture_iff` |
| Concluding remark (2): it follows from `Q_{0,m} ⪰ ((m+1)/4)(I − Π)` | `remark_heatbath` |

**Every label.** [`INDEX.md`](INDEX.md) goes through the paper label by label: each lemma, proposition and
displayed equation, with the Lean theorem that proves it and whether it is the exact statement or an
equivalent form (for example, stating `n ≥ 1` where the paper leaves it implicit). None is weaker
than the paper and none is missing. Claims in the running text without a label are listed there
too.

**Axioms.** All of these use only Lean's three standard axioms, `propext`,
`Classical.choice` and `Quot.sound`. The development contains no `sorry`.

**Not formalized.**
- The paper's numerical computations, `gap(L_n) = n` for `n ≤ 19`. The paper presents them as
  evidence, not as results.
- The conjecture itself.

### The one assumption

`DyckCert.OneSided.CGMContraction` is the entropy contraction of Cryan, Guo and Mousa
(*Modified log-Sobolev inequalities for strongly log-concave distributions*, Ann. Probab. 49
(2021) 506–525), in the case the paper uses: the uniform distribution on the bases of a
matroid, which is a special case of their theorem.

- **Statement.** Let `ℬ` be any nonempty finite family of `r`-sets satisfying the
  basis-exchange axiom (the bases of a matroid), and let `g ≥ 0`. Then
  `|ℬ|·Ent(g) ≤ ∑_{B∈ℬ} ∑_{e∈B} Ent(g | bases containing B∖{e})`, which is
  `Ent(g) ≤ r·E[Ent(g | J)]`.
- **Use.** Among the results in `Main.lean`, only the two upper bounds take it. The
  intermediate upper-bound steps marked "assumes CGM" in `INDEX.md` take it too; nothing else
  does.

Nothing else is assumed:
- **The matroid deletion (Poincaré) inequality**, which the paper proves in Appendix A.1.3, is
  formalized for every matroid.
- **From continuous to discrete time.** The paper cites Levin and Peres, *Markov Chains and
  Mixing Times*, 2nd ed., Theorem 20.3(ii) and Lemma 20.4, for this step. We prove
  Theorem 20.3(ii) for any finite chain, and Lemma 20.4 in the form `η_m ≤ 1/8` for all large `m`,
  which is all the argument uses. The full limit `η_m → 0` is not formalized.

## Layout: one folder per section of the paper

| Folder | Paper |
|---|---|
| `Setup/` | §1: Dyck words, the chain `P_n`, laws, total variation, stationarity |
| `LowerBound/` | §2: the lower bound (drift, concentration, stationary midpoint height; TV → 1 in `TVtoOne`) |
| `CompletionCliques/` | §3: completion cliques and their dissipation budget |
| `TowardsUpperBound/` | §4: ordered completion degrees, one-sided factorization, the two-ended reveal, ballot and bridge counts, the correlation bound, boundary heights |
| `UpperBound/` | §5: defective MLSI, entropy decay, warm start, the spectral finish, continuous vs. discrete time (`LPW/`, `LPWEta/`), and every fixed ε′ (`AllEps`) |
| `SpectralGap/` | Appendix A: gap ≤ n, the n/12 proof (`GapTwelve/`), the matroid step (`MatroidPoincare/`), clone sectors and the invariant quotient, the all-cut proof (`AllCutFrame/`, `AllCut/`), the heat-bath comparison, the concluding remark on the exact gap (`ExactGapRemark`) |
| `Main.lean` | the main results of the paper, with full statements (assembled in `Core.lean`) |
| `INDEX.md` | every label of the paper and its Lean theorem |

Conventions:
- **Positions.** Positions in a word are 0-indexed. The paper's clone block `B_j` is
  `cloneSwap (j−1)`.
- **Unnormalised forms.** Quadratic forms are written without the `1/C_n` factor, which cancels
  in every Rayleigh quotient. So `dirich n f = ∑_{edges} (f x − f y)²` is `⟨f, L_n f⟩`, and
  `nrm2 n f = ∑ f²`.

## Building and checking

You need [elan](https://github.com/leanprover/elan). The Lean version is pinned in
`lean-toolchain`.

```
lake exe cache get      # download prebuilt mathlib
lake build
lake env lean scripts/CheckAxioms.lean
```

The last command prints the axioms of every theorem in `Main.lean` and `INDEX.md`.
