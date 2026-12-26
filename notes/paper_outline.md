# Paper outline (draft for discussion)

Working title: *Exact uniform sampling of regular graphs of every degree in expected polynomial time*.

Sources: `notes/full_proof.md` (Parts I–V, cited below as P-I … P-V), `notes/im_explicit.md`, `formal/STATEMENT.md`.
Target: about 30–35 arXiv pages (about 15–18k words), like Gao–Wormald (37 pp) and Arman–Gao–Wormald (23 pp).
Page estimates below are arXiv pages (about 500 words each).

**Decided:** the main theorem is stated in existence form. Its constants come from the O(·) bounds of [IM] and from
the switching lemmas; the proof is constructive, and the constants are not worked out in the paper.

## Principles

- **The paper explains; the Lean proof certifies.** Every statement in the paper is proved or cited; mechanical
  parts (explicit constants, bit-level computation) are stated precisely and sketched, with a pointer to the
  certificate.
- **The most digestible proof, not the formal one.** The base text is `full_proof.md`. Where a simpler or clearer
  argument exists, the paper uses it, whether or not it matches the Lean proof; the differences are not tracked.
- **Ideas before estimates.** Section 2 gives the whole argument at the level of ideas. The algorithm and its
  exactness (Sections 6–7) come before the rare-event estimates (Section 8), which are used only for the running time.
- **Separate exactness from speed.** Exactness depends on four inequalities (E1)–(E4) (P-V.5′); everything else
  only affects the running time. The paper says so early and organises the proof around it.
- **No constant-chasing.** Constants are named and their dependencies stated (which ones exactness needs, the order
  in which they are chosen); their values are not derived.
- **Smooth, don't belabour.** Use O(·), "for n large enough" and "a constant depending only on …". Prove the key
  lemmas; give routine estimates (Chernoff and union bounds, switching counts) as short sketches. Present corrected
  statements only, without the history of earlier versions. A statement that is slightly imprecise but clearly
  repairable by a reader who knows what it means is acceptable.
- **Numerics in a remark.** Every quantity used is computable to any required precision in polynomial time, and a
  coin with a computable bias can be flipped exactly by lazy comparison with a uniform random real. One remark, no
  appendix.
- **Cite, don't reprove.** Whatever others did before us is cited (see writing_plan.md §5 for the candidates).
- **Reusable parts are stated in reusable form.** The framework of Section 3 (sequential acceptance–rejection with
  computable upper bounds, Bernoulli factories, switching samplers with computable per-graph probability) is stated
  for general exposure trees, not only for SAR-FULL.

## 1. Introduction (3 pp)

*Takeaway:* the problem, why d ≳ √n was open, what is proved, and what is new in the method.
- The problem; approximate sampling (switch chain) versus exact sampling.
- Prior exact samplers and their ranges: McKay–Wormald 1990 (d = O(n^{1/3})); Gao–Wormald
  [arXiv:1511.01175](https://arxiv.org/abs/1511.01175) (d = o(√n)); Arman–Gao–Wormald
  [arXiv:1905.03446](https://arxiv.org/abs/1905.03446) (faster, d = o(√n)); Gao–Greenhill
  [arXiv:1807.00964](https://arxiv.org/abs/1807.00964) (d-factors; states that d ≳ √n is open). Why switching methods
  stop near √n: the configuration model is simple with probability e^{−Θ(d²)}. *To be checked against the sources,
  and the review extended to 2025–26.*
- Small degrees d ≤ n^{1/4} are covered by McKay–Wormald 1990 (and d = o(√n) by Gao–Wormald); our algorithm covers
  n^{1/4} < d ≤ n/2, which is new for d ≳ √n (and, by complementation, for n − d ≳ √n).
- **Theorem 1.1.** For all n and 1 ≤ d ≤ n − 1 with nd even, an algorithm using fair coins outputs an exactly uniform
  d-regular graph on [n] in expected time poly(n).
- What is new: building an exact sampler from *asymptotic* enumeration (Isaev–McKay
  [arXiv:2508.18731](https://arxiv.org/abs/2508.18731)), by turning approximate counts into exactly superadditive upper
  bounds and flipping the acceptance coins exactly with a Bernoulli factory.
- Verification: one paragraph (the theorem is checked in Lean 4; what the formal statement says; trust base;
  artifact). Organisation of the paper.

## 2. Overview of the algorithm and the proof (4 pp) — now Section 1.1, "The idea of the proof"; later sections renumbered 2–8

*Takeaway:* the reader can reconstruct the proof's architecture without the estimates.
- **The exposure tree** (P-I.1). Nodes are partial graphs; exposing a vertex chooses its neighbourhood among the
  residual vertices; leaves are graphs. *Figure 1: a small exposure tree.*
- **Sequential acceptance–rejection.** With an upper bound U on the number N of completions that is superadditive
  (Σ_children U ≤ U), moving to child c with probability U(c)/U(v) outputs every graph with probability 1/U(root).
  The three requirements of the whole paper:
  1. U is superadditive (exactness);
  2. the step can be performed exactly although ρ = ΣU(c)/U(v) is a sum over exponentially many children
     (exactness);
  3. the walk rarely visits nodes where the step is expensive (speed).
- **Requirement 1 at most nodes: asymptotic enumeration.** At "tame" nodes the β-model and [IM] give
  N = F_p(1 + O(m^{−p})). The factor K_m (a convergent product) turns this into an exactly superadditive
  U = Γ·F_p·K_m.
- **Requirement 2: Bernoulli factory.** A base coin of probability ρ/B̃ is easy (propose a child from q, accept with
  probability U(c)/(q(c)U(v)B̃)); Huber's factory turns it into a coin of probability ρ. This needs the envelope
  w ≤ B̃, i.e. a proposal close to the true conditional law of the exposed row: the conditional-Bernoulli law of the
  β-model, controlled by the swap identity (TILT).
- **Where asymptotics fail.** Nodes with a vertex of extreme residual degree, or many deviating vertices, or low
  density. There U is the exact count (BASE, exponential in m but used only at small or rare nodes), or comes from a
  switching sampler whose per-graph output probability is computable (FB, FB′).
- **Requirement 3: rare events.** SAR visits v with probability U(v)/U(root) = O(P(the uniform graph's path passes
  v)). So the cost is controlled by large deviations of the uniform random regular graph's exposure process, with an
  adaptive exposure order that removes out-of-band vertices before they become severe.
- *Table 1: node types (BASE, FALLBACK, HAND-OFF, OUT-OF-BAND, TAME), their U, their step, and where each is used.*
- Roadmap of Sections 3–8.

## 3. Exact sampling from upper bounds (3 pp; P-I)

*Takeaway:* a general toolkit, independent of regular graphs.
- **Lemma 3.1 (SAR)** and **Lemma 3.2 (visit probabilities)**: full proofs (telescoping).
- **Lemma 3.3 (hand-off)**: a subtree may be finished by any algorithm with exact per-completion probability c; set
  U = 1/c.
- **Lemma 3.4 (Bernoulli-factory step, SAR-BF)**: Huber's linear factory [H]
  ([arXiv:1308.1562](https://arxiv.org/abs/1308.1562)) stated as used; lazy comparison of computable reals.
- **Lemma 3.5 (leaf coins)**: terminal nodes with U = N never computed; one run of the sampler AND a computable coin
  (P-I.7). Remark: why U = N rather than U = 1/c at fallback nodes (the excess e^{O(D)} cannot be absorbed).
- **Lemma 3.6 (exact counting, BASE)**: N(y) in 8^m·poly(m) by recursion over degree multisets.
- *Figure 2: one SAR-BF step (proposal, base coin, factory, acceptance).*
- Remark: the "implicit node" construction (P-I.4) is not used; omit or mention in one sentence.

## 4. The β-model and asymptotic enumeration (5 pp; P-II)

*Takeaway:* at tame nodes, approximate counts and a good proposal are available, with uniform constants.
- β-model, β*(y), tameness, the weighted signless Laplacian.
- **Theorem 4.1 ([IM] Theorems 1.2 and 1.4, as used)** on hosts K_m and K_m − av: the count formula F_p and edge
  probabilities, with the uniformity of constants (their §1.1), cited as stated. (The extra orders (ℓ₀⁺, r₀⁺) of
  full_proof.md were needed only for the explicit constant c_p = 17; the existence form uses [IM]'s own orders.)
- **Lemma 4.2 (QINV)**: inverse of a weighted signless Laplacian, via the Dobrushin coefficient. Short proof.
- **Lemma 4.3 (mean-value control of β\*, MV)**: continuation argument. Short proof.
- **Lemma 4.4 (TAME-λ, two-sided)**: a near-regular bulk plus bounded-ratio outliers is tame. Proof sketch
  (explicit candidate β̂, small residual, then MV).
- **Lemma 4.5 (SWAP)**: the exact switching identity (i) and its asymptotics (ii). Full proof.
- **Lemma 4.6 (TILT)**: the conditional-Bernoulli proposal is within e^{K₃} of the true row law. Full proof.

## 5. Switching samplers with computable per-graph probability (4 pp; P-III)

*Takeaway:* fallback and hand-off samplers whose output probability per graph is known exactly.
- Configuration model; d- and l-switchings. *Figure 3: the two switchings.*
- **Lemma 5.1 (CPROB)**: forward/backward rejection along a DAG of strata gives a computable per-graph probability.
  Full proof.
- **Lemma 5.2 (initial set)** via Lu–Székely [arXiv:0905.3983](https://arxiv.org/abs/0905.3983) (canonical events,
  negative dependency).
- **Lemma 5.3 (success probabilities, FB-SUCC)**: e^{−C·D} for FB, ≥ ½ − o(1) for FB′ at low density (the O(·) form,
  P-III.3; the explicit FB-SUCC′ is not needed).
- The forward/backward counting bounds (FB-F, FB-B, FB-L): stated with O(·) error terms; counting sketched in a few
  lines, as in Gao–Wormald.

## 6. The algorithm SAR-FULL (3 pp; P-V.1–V.2)

*Takeaway:* the complete algorithm, in one place.
- Reductions: complementation (d ≤ (n − 1)/2) and McKay–Wormald 1990 (d ≤ n^{1/4}).
- Degree ratios, the inner, formula and severe bands. *Figure 4: the bands on the ratio axis.*
- Constants, in the order they are chosen (V.1), presented as a short list with their roles.
- Node classification and the step at each type (V.2). *Algorithm box.*
- Remark on computing with reals (β̃, F_p, q(S) to any precision; lazy coins). One paragraph.

## 7. Exactness (2 pp; P-V.3–V.4)

*Takeaway:* SAR-FULL is exactly uniform, given (E1)–(E4).
- (i) Formula validity: every formula node and all its children are tame (TAME-λ).
- (ii) Superadditivity (E1), with the K_m telescoping.
- (iii) Envelopes (E2), hand-off excess (E3), fallback envelope (E4).
- **Theorem 7.1**: exact uniformity, and acceptance probability Θ(1).

## 8. Rare events and the running time (6 pp; P-IV, P-V.5)

*Takeaway:* why the expensive nodes are visited rarely enough.
- From SAR-FULL to the uniform graph (visit probabilities, Lemma 3.2).
- **Lemma 8.1 (HYP)**: hypergeometric tails.
- **Lemma 8.2 (row-exposure domination, RD)**: conditioning on typical prefixes, rows are dominated by products of
  Bernoullis; the cap |J| ≤ η₁D_s and why it is needed (P-IV.2, the corrected statement).
- **Lemmas 8.3–8.4 (KFOLD, JOINT)**: many extreme or deviating vertices are exponentially unlikely.
- **Lemma 8.5 (QUEUE)** and **Lemma 8.6 (ORDER)**: the adaptive order keeps the residual set close to a fixed suffix.
- **Theorem 8.7**: expected time poly(n), summing stage by stage.
- *Figure 5 (optional): the adaptive order and the window of QUEUE.*

## 9. Remarks and open problems (1.5 pp)

- Which constants exactness depends on ((E1)–(E4)), and that larger choices also work; the constants are huge, so
  the algorithm is polynomial but not practical.

- General degree sequences: the internal nodes already handle tame sequences; what is missing at the root.
- Bipartite graphs and contingency tables (the starting point of this project: Fu–Qin–Wang
  [arXiv:2606.22636](https://arxiv.org/abs/2606.22636)).
- Making the method practical: smaller constants, or a different source of superadditive bounds.
- The framework of Section 3 for other self-reducible structures.

## Appendices

None planned.

## Decisions this outline leaves open

See writing_plan.md §5.
