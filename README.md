# Erdős Problem #711

[Paper (PDF)](paper/erdos711.pdf) · [LaTeX source](paper/erdos711.tex) · [Problem statement](https://www.erdosproblems.com/711)

For integers $n \ge 1$ and $m \in \mathbb Z$, let $f(n,m)$ be the least integer $H$ such that $(m, m+H)$ contains pairwise distinct integers $a_1, \ldots, a_n$ with $k \mid a_k$ for $1 \le k \le n$. Let $F(n) = \max_{m \in \mathbb Z} f(n,m) - 1$ be the least interval length $H$ guaranteeing distinct multiples of $1, \ldots, n$ in every $H$ consecutive integers, and let $h_{\mathbb P}(n)$ be the analogous quantity for the primes up to $n$.

## Results

1. **Global elementary upper bound and prime equivalence (Theorem 1).** For all $n \ge 1$,
   $$
   F(n) \ll \frac{n^{4/3}}{(\log 2n)^{1/3}},
   $$
   with an absolute implied constant, proved by elementary means. This improves the $n^{4/3}\exp(O(\log n / \log\log n))$ bound of [Chen–Korsky (2026)](https://arxiv.org/abs/2607.26450v2) to match their prime bound $h_{\mathbb P}(n) \ll n^{4/3}/(\log n)^{1/3}$. Moreover, $F(n) = o(n^{4/3}/(\log n)^{1/3})$ if and only if $h_{\mathbb P}(n) = o(n^{4/3}/(\log n)^{1/3})$.
2. **Moderate and almost-all starting points (Theorem 2).** Let $\alpha = 1.67513\ldots$ be the largest root of $x^3 - 4x + 2 = 0$, and put $\lambda_2' = \frac{\alpha}{2(1+\alpha)} = 0.313093\ldots < \frac{1}{3}$.
   - For each fixed $\xi > 0$, uniformly for $0 \le m \le \exp(n^\xi)$, $f(n,m) \le n^{1 + \max(\lambda_2',\,\xi) + o(1)}$, beating the $4/3$ exponent for every fixed $\xi < 1/3$.
   - For each fixed $\xi > 0$, uniformly for $0 \le m \le \exp(n^\xi)$, $f(n,m) \le n^{1 + g(\xi) + o(1)}$ with $g(\xi) = \max_{r \in \mathbb Z,\, r \ge 1} \min(r\xi, 1/(r+1)) < \sqrt{\xi}$; in particular $f(n,m) \le n^{1+o(1)}$ uniformly for $0 \le m \le \exp(n^{o(1)})$.
   - For all $\varepsilon, A > 0$ and $T \ge 1$, $f(n,m) \le n^{1+\varepsilon}$ holds for all but $O_{\varepsilon,A}(T n^{-A})$ integers $1 \le m \le T$.
3. **Prime-core reduction (Theorem 3).** Put $\lambda_F = \limsup_{n\to\infty} \log F(n)/\log n - 1$, $\lambda_{\mathbb P} = \limsup_{n\to\infty} \log h_{\mathbb P}(n)/\log n - 1$, and let $\lambda_{\mathbb P}^*$ be the prime exponent with a small proportion of each row deleted (the infimum of $t$ for which there exist $c_0,\delta>0$ such that every prime set $S \subset (P,2P]$ with $L \in [P^t, P/16]$ multiples per prime in an interval $I$ satisfies $|V| \ge P^\delta |S|$ whenever $V \subset I$ misses at most $c_0 L$ multiples of each $p \in S$). Then $0 \le \lambda_{\mathbb P} \le \lambda_{\mathbb P}^* \le 1/3$ and
   $$
   \lambda_{\mathbb P} \le \lambda_F \le \max\!\Bigl(\lambda_2',\; \min\!\bigl(\lambda_{\mathbb P}^*,\; \tfrac{1}{4 - 3\lambda_{\mathbb P}}\bigr)\Bigr).
   $$
   In particular, $\lambda_F < 1/3$ if and only if $\lambda_{\mathbb P} < 1/3$, and if $\lambda_{\mathbb P}^* \le 1/3 - c$ with $0 < c \le 1/3 - \lambda_2'$, then $\lambda_F \le 1/3 - c$.

## Lean verification

[Lean source (`Erdos711.lean`)](lean/Erdos711.lean) · [Katz–Tao formalization (`KatzTao.lean`)](lean/KatzTao.lean) · [Pinned toolchain](lean/lean-toolchain)

Lean 4 v4.36.0 formalizes four finite ingredients used in the proof of Theorem 1 (`lean/Erdos711.lean`) together with the full rational finite-slope Katz–Tao theorem (`lean/KatzTao.lean`):

- `prime_row_deletion_bound`: Lemma 2.1 at $\beta = 2$ and $\ell \ge 32$ with at most $\ell/64$ deletions per row, giving $s\ell \le 4|V|$, or ($|V| \le s$ and $s\ell^3 \le 64|V|^2$), or ($|V| > s$ and $s^2\ell^3 \le 64|V|^3$).
- `quotient_interval_divisibility_mean`: for $e \ge 1$, the cleared-denominator bound $e \cdot |\{z \in Z : e \mid z\}| \le \ell + e$ on an interval of $\ell$ consecutive integers.
- `fibre_overlap_union_bound`: the fibre union bound $B |\bigcup_a V_a| \ge \sum_a |V_a|$ under overlap at most $B$.
- `disjoint_block_hall_matching`: passage from Hall's condition on disjoint blocks to a simultaneous injective matching of $1, \ldots, n$.
- `KatzTao.katz_tao`: for every $\alpha > 1$ with $\alpha^3 - 4\alpha + 2 = 0$ and every $\beta > \alpha$, there exists a nonempty finite set of rational slopes $R \subset (\mathbb Q \cup \{\infty\}) \setminus \{-1\}$ such that $|\pi_{-1}(G)| \le (\max_{r \in R} |\pi_r(G)|)^\beta$ for every finite $G \subset \mathbb Z^2$ (exact constant $1$, via finite Shannon entropy and a telescoping potential).
- `KatzTao.four_slope` / `KatzTao.four_slope_inj`: elementary counting proof of $|\pi_{-1}(G)|^4 \le N^7$ ($\beta = 7/4$, slopes $\{0, 1, 2, \infty\}$, constant $1$).

The following are outside the formalization:

- The deduction of Lemma 2.1 for $\beta < 2$ from `KatzTao.katz_tao`, the smooth-divisor and prime-scale Markov bounds, the double-fibering composite bound (Proposition 5.1), the asymptotic estimates, and Theorems 1–3 themselves.

Both Lean files have zero `sorry` and use only `propext`, `Classical.choice`, and `Quot.sound`.

With [Elan](https://github.com/leanprover/elan) installed, run the following from the repository root:

```sh
cd lean
lake exe cache get
lake build Erdos711 KatzTao
lake env lean Erdos711.lean
```

The last command prints the axiom dependencies of all four declarations.

## AI assistance

AI tools, including OpenAI Codex and Anthropic Claude, assisted with mathematical exploration, proof development, the Lean formalization, and preparation of the manuscript.
