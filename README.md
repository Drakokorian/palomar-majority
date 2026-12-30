# Four colours suffice for strong majority edge-colouring

**Daniel Cahill** · [Preprint](https://hexagonmath.org/2612.10467v1) · [Statement](Challenge.lean) · [Proof](Solution.lean)

Every finite simple graph with no leaf adjacent to a vertex of degree two admits an edge-colouring with four colours in which each colour occupies at most half the other edges meeting any given edge. A triangle with a pendant edge shows that four colours are necessary.

## What the proof covers

Vertices are numbered from zero. Each edge occurs exactly once with its smaller endpoint first. The endpoint degree sum cannot be three. This excludes exactly the forbidden leaf configuration. Isolated vertices and isolated edges are allowed. The paw satisfies the hypotheses but admits no colouring with three colours.

- `Majority.strong_majority_four` — Conjecture 14, universal upper bound
- `Majority.paw_admissible` — Sharpness example, admissibility
- `Majority.paw_sharp` — Sharpness example, three-colour impossibility

## Proof outline

The proof splits and pads local configurations, then studies paths between the remaining branching vertices. Exchanges on alternating chains isolate the colouring obstructions. Coordinated colour choices along a matching lift the local assignments to the original graph. The lower bound reduces the paw to a finite test of three-colour assignments.

## Sources and earlier work

- [Strong majority colorings of graphs](https://arxiv.org/abs/2605.23828). Conjecture 14 supplies the problem and admissibility condition.
- [Strong Majority Edge-Coloring](https://arxiv.org/abs/2607.00212). The earlier five-colour bound and short-path method.
- [The Hilton–Zhao conjecture is true for graphs with maximum degree 4](https://arxiv.org/abs/1703.00959). Lemma 1 motivates the critical-subgraph strategy.
- [Earlier Lean work](https://hexagonmath.org/src/2612.10467v1). Port of the Lean 4.10.0 proof accompanying the preprint. The modules are combined in dependency order, with updated list lemmas and explicit binders.
- [Earlier Lean work](https://demonstrandum-research.org/p/strong-majority/). Related formal work on the five-colour bound and special cases. No dependency on that implementation.

## Reproduction

Lean 4.37.1 with its standard library. Use the pinned toolchain and committed Lake manifest. With Lean installed, run the following from the repository root on Linux with bubblewrap available.

```sh
lake build
lake comparator --config comparator.json
```

The statement in `Challenge.lean` has deliberate proof placeholders. It imports no project code. The separate `Solution.lean` supplies complete proofs and prints their axiom dependencies. The permitted axioms are propositional extensionality, classical choice and quotient soundness.

Local builds and Comparator checks passed with the Lean and Nanoda kernels on macOS, where the Linux sandbox was unavailable. The [Comparator configuration](comparator.json) lists the claims being compared. Local checks do not constitute Palomar registration.

## Authorship and licence

OpenAI Codex (GPT, original version unspecified) developed the mathematical argument, Lean proofs, checks and draft. OpenAI Codex (GPT-6) ported the proof to Lean 4.37.1, prepared the standalone statement and ran local checks. Daniel Cahill directed the research. No independent human peer review or priority determination is claimed.

[MIT](LICENSE), copyright 2026 Daniel Cahill. Cited works and dependencies retain their own licences.
