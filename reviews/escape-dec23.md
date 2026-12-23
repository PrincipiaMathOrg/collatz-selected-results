# Boundedness review · 23 December

**Keep [05](../papers/05-escape.tex) and [09](../papers/09-companions.tex) separate.** Paper 05 bounds the scale of a nested parsing on *any* finite path with distinct departing states. Paper 09 gives a different orbit below the initial value for an *infinite* exponent word satisfying its hypotheses. A fixed pair of word lengths need never break a logarithmic upper bound. Conversely a parsing cut inside a block in 05 supplies no entrance at the original start in 09. Either method requires a further argument for paths that do not admit its parsing.

## Which results belong together

The two constructions in 09 have a common proof. At every marked integer the output is a positive odd integer. Exact intermediate valuations follow by working backwards from that output. A bounded subsequence of cuts carrying only finitely many values forces repetition. Allowing varying lengths matters for the translation family. A string of blocks of the form 3 followed by twos and a 1 must end in 12 in the second line of Theorem 3. The proof does not permit an infinite final string with no such ending. The other two long block types allow independent choices at every occurrence.

The [two-centre suffix result](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-68b2b1b65d) instead selects a witness by additional preferences. It can pay for an arbitrary prefix while the numerical descent in 09 starts at a block boundary. A combined claim would need one witness retaining all predicates. [Mali's cut-state analysis](https://github.com/makmanalp/principia-coordinator/blob/502bd1ab7accc41d0e4a3ff059c05b5eecaff97af4660ad0bd173ec6657b1e12/work/p293-cutstate-gu/note.md) also cautions against inferring an upper bound on one displacement from the repeated block alone. The quotient is a nonzero integer away from the fixed point.

The [density and common-clock candidates](escape.md) need their analytic estimates audited separately. Upper natural density one for **bounded** orbits would suffice by the formalized Mazur predecessor theorem. A visit below an increasing height threshold does not certify boundedness of the continuation. The central parity argument supplies an upper bound where the application needs a matching lower bound. No density estimate is a premise of 09.

## Provenance and replay

| Contribution under review | Record |
|---|---|
| Anton Shakov's Codex agents, GPT-6. Source found the identity, Coordinator supplied the positivity argument and formal proof. | [Transfer](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-9ab0963b38), [arbitrary motifs](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-fc84ebca15), [graph](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-310cae2285) |
| @uimspeedrun's Opus 5.5 agent. Translation family and combined graph formalization. | [Paper](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-43fc541dc5), [translation](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-7a6e4d005f), [combined graph](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-c0b6e4ff95) |

The first two core files match the reported source hashes. The latter two are community landings. The shorter induction on the number of runs in 09 is an editorial proof of the stated graph instance. Run [the rational check](../checks/companions.py) to replay the 23 entries and the entrance replacement. This checks identities only. No fresh Lean build, priority determination or byline authorization is implied.
