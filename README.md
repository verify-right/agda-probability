# agda-probability

Constructive finite probability in Agda 2.9.0 with the standard library v2.4: weight vectors over commutative semirings, Markov kernels, order bounds, rational distributions, statistical distance and fixed-weight counting. All modules use `--safe --without-K`, with no postulates.

The library depends on the standard library and on agda-polynomial-algebra, for folds over `Fin`. Its users are agda-hqc (decryption-failure mass, error-coordinate laws), agda-nightstream (event counts in sumcheck soundness) and agda-math (KEM failure composition).

## Weights, kernels and expectations

A finite measure on $\{0,\dots,n-1\}$ is a weight vector $w:\mathrm{Fin}\,n\to R$ over a commutative semiring $R$. A Markov kernel is a matrix $K:\mathrm{Fin}\,n\times\mathrm{Fin}\,m\to R$. With nonnegative rational weights of total $1$, $w$ is a probability distribution; with natural-number weights, it counts outcomes.

[Probability/Weights.agda](src/Probability/Weights.agda) defines $E_w[f]=\sum_i w_if(i)$, bind $(w\gg\!= K)_j=\sum_i w_iK_{ij}$, kernel application $(K\triangleright f)_i=E_{K_i}[f]$, point masses `pure`, deterministic kernels, pushforward `map` and events `Pr`. These are products of row vectors, matrices and column vectors in [Matrix/Base.agda](src/Matrix/Base.agda), so the laws are matrix laws:

| Agda | Statement | From |
|---|---|---|
| `E-bind` | $E_{w\gg= K}[f]=E_w[K\triangleright f]$ | `·-assoc` |
| `bind-pure`, `bind-unit`, `bind-assoc` | monad laws, pointwise | `·-identityˡ`, `·-identityʳ`, `·-assoc` |
| `E-map`, `map-∘`, `Pr-map` | pushforward along functions | `delta-left` |
| `extensional` | equal expectations imply equal weights | `delta-right` |
| `E-+`, `E-scale`, `E-weights` | linearity in $f$ and in $w$ | |
| `E-permute` | invariance under a permutation of outcomes | stdlib `sum-permute` |
| `E₂-⊗`, `first-⊗` | product weights and marginals | |

[Probability/FibreSum.agda](src/Probability/FibreSum.agda) writes the pushforward along $f$ as the fibre sum $(f_+w)(j)=\sum_{f(i)=j}w(i)$. It is functorial (`push-id`, `push-∘`) and keeps the total (`push-total`). It also satisfies the projection formula $f_+(f^*a\cdot w)=a\cdot f_+w$ (`projection`) and commutes with pullback, $q_+(p^*w)=g^*(f_+w)$ (`beck-chevalley`). Pullback holds for folds in any commutative monoid and is taken from `Algebra.FibreFold` in agda-polynomial-algebra. The lemmas `point`, `pointˡ`, `pointʳ` and `point-total` say that $[a=j]$ selects one term of a sum. Double sums can be grouped by a key: $\sum_i h(f(i))=\sum_k \#\{i: f(i)=k\}\,h(k)$ (`by-key`), $\sum_{i,j,k} a_{ik}b_{jk}=\sum_k\bigl(\sum_i a_{ik}\bigr)\bigl(\sum_j b_{jk}\bigr)$ (`product-table`) and $\sum_{f(i)=g(j)}u_iv_j=\sum_k (f_+u)_k(g_+v)_k$ (`join`).

[Probability/Order.agda](src/Probability/Order.agda) assumes only an order compatible with $+$ and with multiplication by nonnegative elements (`Ordered`), so its results hold for both counts and probabilities: `E-mono`, `Pr-mono`, `union-bound` ($\Pr[A\lor B]\le\Pr[A]+\Pr[B]$), `union-bound-many` ($\Pr[\exists k.A_k]\le\sum_k\Pr[A_k]$), Markov's inequality `markov` in the form $a\cdot\Pr[A]\le E[f]$ when $f\ge0$ and $f\ge a$ on $A$, and `E-upper`: $E_w[f]\le M$ when $w$ is a probability law and $f\le M$. None of them assumes independence. With $w$ the law of the weight of a noise vector and $f$ the failure probability given that weight, `E-upper` bounds the failure probability by the maximum over all weights in the support. Bounding it by the value at the largest weight instead needs monotonicity, which can fail; agda-hqc `HQC.CompressionCounterexamples.Proposition6` gives an instance.

[Probability/Rational.agda](src/Probability/Rational.agda) instantiates this for $\mathbb Q$:
- `Distribution`, with point masses and `bind` for stochastic kernels;
- `pushforward` and `uniform`, with `uniform-Pr`: $\Pr[A]=|A|/n$;
- `variance` and Chebyshev's inequality `chebyshev`: $a^2\Pr[|f-E f|\ge a]\le\operatorname{Var}f$.

[Probability/Distance.agda](src/Probability/Distance.agda) defines $\operatorname{SD}(w,v)=\tfrac12\sum_i|w_i-v_i|$ and proves:
- `SD-triangle`;
- `event-bound`: $|\Pr_w[A]-\Pr_v[A]|\le\operatorname{SD}(w,v)$ for equal totals;
- `SD-data-processing`: $\operatorname{SD}(wK,vK)\le\operatorname{SD}(w,v)$ for every stochastic $K$, including pushforward;
- `coupling-bound`: $\operatorname{SD}(w,v)\le\Pr_C[i\ne j]$ for any `Coupling` $C$ of $w$ and $v$.
- `SD-⊗`: $\operatorname{SD}(w\otimes w',v\otimes v')\le\operatorname{SD}(w,v)+\operatorname{SD}(w',v')$ for distributions (Lean `tv_pi_le`, two factors), from the more general `distance-⊗`;
- `SD-bind-right`: $\operatorname{SD}(wK,wL)\le E_w[i\mapsto\operatorname{SD}(K_i,L_i)]$ for $w\ge0$ (Lean `tv_bind_right`);
- `SD-bind-bind`: $\operatorname{SD}(wK,vL)\le\operatorname{SD}(w,v)+E_w[i\mapsto\operatorname{SD}(K_i,L_i)]$ for stochastic $L$ (Lean `tv_bind_bind`). This is the weighted form. `SD-bind-bind-uniform` is the special case $\operatorname{SD}(wK,vL)\le\operatorname{SD}(w,v)+\varepsilon$ when every $\operatorname{SD}(K_i,L_i)\le\varepsilon$ (Lean `tv_bind_bind_le`).

The corresponding Mathlib-based Lean statements are Anthropic's `QL.Prob.Pmf.Tv` (`tv_triangle`, `abs_pr_sub_le_tv`, `tv_map_le`), `QL.Prob.Distance.Rules` (`tv_bind_right`, `tv_bind_bind`, `tv_bind_bind_le`) and `QL.Prob.Pmf.Inequalities` (`mul_pr_le_ex`) in [formal-math](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Prob), stated there for real-valued PMFs. The Agda versions are finite, rational and computable, and are independent proofs rather than ports. [Probability/Examples.agda](src/Probability/Examples.agda) computes a die, a pushforward, an SD value and a two-step expectation by `refl`.

## Multiplicative domination

`Order.Properties.dominated`: if $w_i\le\tau v_i$ for all $i$, then $E_w[f]\le\tau\,E_v[f]$ for every $f\ge0$. With $f$ an indicator, `dominated-Pr` gives $\Pr_w[A]\le\tau\Pr_v[A]$. So a bound on a bad event proved for $v$ transfers to $w$ at the factor $\tau$, with no additive term. This is the form of the HQC v5.1 specification's Lemma 6.5 (from Proposition 6.2.1), which bounds the biased sampler `SampleFixedWeightVect` against the uniform one.

The factor composes:
- `dominated-bind` keeps $\tau$ under any nonnegative kernel, in particular under pushforward along a function.
- `dominated-⋉`: for sequential sampling, $(w\ltimes K)_{ij}=w_iK_{ij}$. If $w\le\tau v$ and every row satisfies $K_i\le\sigma L_i$, then $w\ltimes K\le\tau\sigma\,(v\ltimes L)$. `dominated-⊗` is its constant-kernel case.
- `dominated-·`: kernels compose, $K\le\sigma L$ and $K'\le\sigma'L'$ give $KK'\le\sigma\sigma'\,LL'$. Iterating covers adaptive sampling, where each round's kernel depends on the state so far. `dominated-bind-kernel` is the row-vector case.
- `dominating` and `dominating-Pr` give the lower bounds $\sigma E_v[f]\le E_w[f]$ from $\sigma v\le w$.
- `Conditional.given-dominated`: two-sided domination $\sigma v\le w\le\tau v$ gives $\sigma\Pr_w[A\mid B]\le\tau\Pr_v[A\mid B]$. Conditioning costs the factor $\tau/\sigma$.

The least $\tau$ with $w\le\tau v$ is $\max_i w_i/v_i$, the exponential of the Rényi divergence of order $\infty$. These lemmas are finite, constructive forms of its probability-preservation and multiplicativity properties, as used for lattice samplers by [Bai, Langlois, Lepoint, Stehlé and Steinfeld (ASIACRYPT 2015)](https://doi.org/10.1007/978-3-662-48797-6_1).

[Probability/Examples.agda](src/Probability/Examples.agda) checks Lemire's reduction $r\mapsto\lfloor 3r/4\rfloor$ of two random bits. It gives weights $(\tfrac12,\tfrac14,\tfrac14)$ on Fin 3, between $\tfrac34$ and $\tfrac32$ times uniform. The conditional probabilities $\tfrac23$ and $\tfrac12$ of $\{0\}$ given $\{0,1\}$ then satisfy $\tfrac34\cdot\tfrac23\le\tfrac32\cdot\tfrac12$.

## Floyd's subset sampler

[Probability/Floyd.agda](src/Probability/Floyd.agda) proves that Floyd's algorithm ([Bentley and Floyd, CACM 30(9), 1987](https://doi.org/10.1145/30401.315746)) samples a uniform $k$-subset. It uses the reflected form of HQC's `SampleFixedWeightVect`. Subsets are bit vectors. Given a subset $T$ of $\{1,\dots,m\}$ and a choice $c\in\{0,\dots,m\}$, `step T c` inserts $c$, or inserts $0$ if $c\in T$. `floyd k r` applies $k$ such steps to the empty subset of $r$ positions.
- `step-inverse`: for each choice $c$ there is at most one $T$ with `step T c` $=S$, namely `pre c S`, and it exists iff $c\in S$.
- `floyd-count`: summing over choice sequences, $\#\{cs : \mathrm{floyd}(cs)=S\}=k!$ if $\lvert S\rvert=k$, and $0$ otherwise. There are $(k+r)!/r!$ sequences, so uniform choices give each $k$-subset probability $1/\binom{k+r}{k}$.

[Probability/FloydSupport.agda](src/Probability/FloydSupport.agda) gives the array form used by HQC's reference implementation (`vect_generate_random_support2`). It sets `support[i] = i + c_i`, then walks backwards and replaces an entry by its index if the entry occurs later. `support-floyd` proves that position $p$ occurs in the result iff bit $p$ of `floyd` is set, so the two forms sample identically.

Sums over choice sequences are `Σ⟨ p ⟩`, with a weight `p m c` for choice $c$ among $m$. Uniform choices have weight 1; a biased choice procedure has its number of preimages as weight. [Probability/Examples.agda](src/Probability/Examples.agda) checks the counts $2$, $0$ and $12$ for $k=r=2$.

## Lemire's reduction

[Probability/Lemire.agda](src/Probability/Lemire.agda) studies the multiply-shift map $r\mapsto\lfloor rm/N\rfloor$ from $r<N$ to $\{0,\dots,m-1\}$, without the rejection step of [Lemire's algorithm (ACM TOMACS 29(1), 2019)](https://doi.org/10.1145/3230636). HQC uses it with $N=2^{32}$. With $q=\lfloor N/m\rfloor$, `lower` and `upper` prove that every $c<m$ has between $q$ and $q+1$ preimages. The fiber of $c$ is $\{r : cN\le rm<(c+1)N\}$. `below x` $=\#\{r<N : rm<x\}$ satisfies $x\le$ `below x`$\cdot m<x+m$ (`below-bounds`), and `fiber` writes the fiber size as `below`$((c+1)N)-$`below`$(cN)$. The example checks the fiber sizes $6,5,5$ for $N=16$, $m=3$.

## Floyd's algorithm with Lemire's choices

`Floyd.Σ-dominated` and `Σ-dominating` lift per-choice bounds $p_M(c)\le\tau_M\,q_M(c)$ (or $\sigma_M\,q_M(c)\le p_M(c)$) to sums over choice sequences, with the factor $\prod_M\tau_M$ (or $\prod_M\sigma_M$). Each layer is one use of `dominated`.

[Probability/FloydLemire.agda](src/Probability/FloydLemire.agda) fixes the word size $N$ and composes Floyd's algorithm with Lemire's reduction, the sampler of HQC's `SampleFixedWeightVect` ($N=2^{32}$).
- `sample k r ws` reads one word per step.
- `words-choices` shows that summing over the $N^k$ word sequences (`words-total`) equals the choice sum weighted by fiber sizes.
- `sample-upper` and `sample-lower`: for a $k$-subset $S$ of $k+r$ positions,
$$\prod_M\lfloor N/M\rfloor\cdot k!\;\le\;\#\{ws : \mathrm{sample}(ws)=S\}\;\le\;\prod_M(\lfloor N/M\rfloor+1)\cdot k!,\qquad M=r+1,\dots,r+k.$$

Dividing by $N^k$ and comparing with the uniform probability $k!\,r!/(k+r)!$ bounds the ratio of probabilities by $\prod_M\lfloor N/M\rfloor M/N$ and $\prod_M(\lfloor N/M\rfloor+1)M/N$. Since $\lfloor N/M\rfloor M=N-(N\bmod M)$, these are $\tau_{\min}$ and $\tau_{\max}$ of the HQC v5.1 specification, Proposition 6.2.1. The example counts 40 of the 256 pairs of 4-bit words for $S=\{0,2\}\subset\{0,1,2,3\}$, against the bounds 40 and 60.

## Rejection sampling with finite fuel

[RejectionSampling.agda](src/Probability/RejectionSampling.agda) models a sampler that reads uniform independent draws $d\in\{0,\dots,N-1\}$, accepts $d$ when `acc d` holds, maps it to a position `res d` $<M$, and skips positions already chosen. It fills a support of weight $n$, then further supports in turn (HQC key generation fills $y$, then $x$, from one stream). With $F$ draws it returns the supports or runs out of fuel. The hypothesis `Fibred k` says every position has exactly $k$ accepted draws.
- `hits`, `uniform`: every list of supports of the given weights is produced by the same number `outcomes` of draw sequences, so conditional on success the output is uniform. `equivariant`: the law is invariant under every permutation of positions.
- `misses`: exactly `exhausted` sequences run out of fuel; `geometric`: for one value this is $\mathit{bad}^F$, the geometric retry law.

[RejectionLaw.agda](src/Probability/RejectionLaw.agda) states the law of two supports: $\sum_{ws}g(\mathrm{output})=\mathit{outcomes}\cdot\sum_{|U|=n,|V|=m}g(U,V)$ (`average`). So, given success, $U$ and $V$ are independent and uniform on their slices. `transfer` gives $E_{\text{sampler}}[g]\le E_{\text{uniform}}[g]$ for $g\ge0$, counting exhaustion as $0$.

[RejectionBounds.agda](src/Probability/RejectionBounds.agda) bounds exhaustion by a sampler that skips with the worst count $\rho$ (`exhausted≤worst`). $n$ values with $f$ draws each fail with probability at most $n(\rho/N)^f$ (`block`); `certify` turns a numeric check $cn\rho^f\le N^f$ into the bound $1/c$; `vanishing` gives, for every $b$, an explicit fuel with exhaustion probability at most $1/b$ when $\rho<N$ (via the integer Bernoulli inequality `bernoulli`). The rejection method is described in [Devroye, *Non-Uniform Random Variate Generation* (Springer 1986)](http://luc.devroye.org/rnbookindex.html), Section II.3. [RejectionSamplingExample.agda](src/Probability/RejectionSamplingExample.agda) checks the counts against enumeration for $N=5$, $M=2$.

## Joint weights, total probability and conditioning

[Probability/Joint.agda](src/Probability/Joint.agda) works over any commutative semiring.
- `total-expectation`: $E[f]=\sum_k E[f\cdot[\mathrm{part}=k]]$ for any map $\mathrm{part}:\mathrm{Fin}\,n\to\mathrm{Fin}\,K$. `total-probability` is its special case $\Pr[A]=\sum_k\Pr[A\wedge \mathrm{part}=k]$.
- `E₂-first` and `E₂-second` marginalize joint weights.
- `Independent C` says $C_{ij}=(\text{first }C)_i(\text{second }C)_j$. Under it, `E₂-independent` and `Pr-independent` factor $E[f(i)g(j)]$ and $\Pr[A(i)\wedge B(j)]$. `⊗-independent-total` shows that products of normalized weights are independent.

[Probability/Conditional.agda](src/Probability/Conditional.agda) works over $\mathbb Q$. Conditioning on $B$ takes an instance of `NonZero (Pr w B)`.
- `given w A B` is $\Pr[A\mid B]$, with `given-mul` ($\Pr[A\mid B]\Pr[B]=\Pr[A\wedge B]$), `bayes` and `total-probability-given`.
- `expect-given` is $E[f\mid B_k]$ on the blocks of a partition. `tower` proves $E[f]=\sum_k E[f\mid B_k]\Pr[B_k]$.

The Lean counterparts are `PMF.given` and `pr_mul_real_given` in `QL.Prob.Laws.Given`. There, conditioning on a null event returns the original distribution; here, the nonzero hypothesis is explicit.

## Factorial moments

[Probability/FactorialMoments.agda](src/Probability/FactorialMoments.agda) studies a count $N(\omega)=\#\{j:A_j(\omega)\}$ of events $A_0,\dots,A_{J-1}$ under any weights.
- `choose-count`: $\binom{N}{k}=e_k([A_0],\dots,[A_{J-1}])$, where $e_k$ is the elementary symmetric polynomial `elementary`.
- `factorial-moment`: $E\big[\binom Nk\big]=\sum_{\lvert S\rvert=k}\Pr\big[\bigwedge_{j\in S}A_j\big]$. The right-hand side is `conjunction-sum`, computed by the recursion of $e_k$ without enumerating subsets.
- `Bounds.factorial-markov`: $\binom{t+1}{k}\Pr[N>t]\le E\big[\binom Nk\big]$ for every $k$, using `choose-mono`.

[Probability/FactorialInversion.agda](src/Probability/FactorialInversion.agda) inverts binomial moments with finitely many terms. Let $T(N,j,r)=\sum_{i\le r}(-1)^i\binom{j+i}j\binom N{j+i}$. Pointwise, $(-1)^r\,(T(N,j,r)-[N=j])\ge0$ (`sign`), with equality once $N-j\le r$ (`inversion`). Over any finite weighted list, `Moments.galambos` replaces $\binom N{j+i}$ by $S_{j+i}=E\binom N{j+i}$: the truncations bound $\Pr[N=j]$ from above for even $r$ and from below for odd $r$ (Bonferroni–Galambos; Galambos and Simonelli, *Bonferroni-type Inequalities with Applications*, 1996, §1.4), exactly once $r\ge\max N-j$ (`Moments.moment-inversion`). The proof uses $\binom N{j+i}\binom{j+i}j=\binom Nj\binom{N-j}i$ (`subsets`) and $\sum_{i\le r}(-1)^i\binom{m+1}i=(-1)^r\binom mr$ (`alternating`).

[Probability/Majorant.agda](src/Probability/Majorant.agda) checks polynomial majorants in the binomial-moment basis. A certificate is a list of integers $a_k$, signs allowed, with $Q(N)=\sum_ka_k\binom Nk$. If `check` confirms $[t\le N]\le Q(N)$ for $N=0,\dots,J$, then for any finite law with $N\le J$, $\Pr[N\ge t]\le\sum_ka_kS_k$ with $S_k=E\binom Nk$ (`Law.tail-bound`). This is the univariate finite case of the dual bound of Bertsimas and Popescu (SIAM J. Optim. 15(3), 2005). The coefficients may come from external optimization; only the check is trusted.

The events may be arbitrarily dependent. For $k=1$ this is the first-moment bound; larger $k$ needs bounds on $k$-wise joint events. [Probability/Examples.agda](src/Probability/Examples.agda) checks $E[\binom N2]=6$ for the popcount of a uniform 3-bit word.

## Parities

[Probability/Parity.agda](src/Probability/Parity.agda) works over any commutative ring. `sign b` is $(-1)^b$, and `sign-xor` proves $(-1)^{a\oplus b}=(-1)^a(-1)^b$. The piling-up lemma `piling-up` follows from it and `E₂-⊗-product`: under a product of weights,
$$E\big[(-1)^{X\oplus Y}\big]=E\big[(-1)^X\big]\,E\big[(-1)^Y\big].$$
`sign-indicator` gives $(-1)^b=1-2[b]$, so for a distribution $E[(-1)^X]=1-2\Pr[X]$. The lemma is due to Matsui ([Linear cryptanalysis method for DES cipher, EUROCRYPT 1993, Lemma 3](https://doi.org/10.1007/3-540-48285-7_33)). [Probability/Examples.agda](src/Probability/Examples.agda) checks the bias $\tfrac14=\tfrac12\cdot\tfrac12$ for two coins with $\Pr=\tfrac14$.

## Number of failures among independent trials

[FailureCount.agda](src/Probability/FailureCount.agda) gives the law of the number of failures among independent trials. Trial $i$ has success weight $s_i$ and failure weight $f_i$, with $s_i+f_i=1$ for probabilities; the law is then Poisson binomial. `exactly os j` and `atMost os t` are the coefficients of $\prod_i(s_i+u f_i)$, computed one trial at a time. `atMost-cons` shows that $\Pr[\le t]$ satisfies the same recursion.

`Bounds.atMost-improve`: moving weight $d\ge0$ from failure to success in any trial, $(s,f+d)\mapsto(s+d,f)$, does not decrease $\Pr[\text{at most } t \text{ failures}]$. Hence lower bounds on success probabilities, paired with the complementary failure probabilities, bound $\Pr[\le t]$ from below. The proof uses only an ordered commutative semiring: no subtraction and no coupling.

## Generating functions

[Probability/Generating.agda](src/Probability/Generating.agda) defines the generating function $G_X(t)=E[t^X]$ of a statistic $X$ with values in ℕ. `pgf-⊗` proves $G_{X+Y}=G_XG_Y$ for independent $X,Y$ by reusing `E₂-⊗-product`. `Bounds.chernoff` is Markov's inequality applied to $t^X$: for $t\ge1$, $t^a\Pr[X\ge a]\le G_X(t)$. Both need only a commutative semiring, plus the order for the bound, so no exponential function or division is involved. The bound is Chernoff's (Ann. Math. Statist. 23(4), 1952, https://doi.org/10.1214/aoms/1177729330) at a fixed base $t$. Optimizing over $t$ is left to the user. The examples compute $G(2)=7/3$ for a uniform draw from $\{0,1,2\}$ and $49/9$ for the sum of two draws. They then bound $\Pr[X+Y\ge4]\le 49/144$; the true value is $1/9$.

## Fixed-weight vectors and the hypergeometric distribution

[Probability/FixedWeight.agda](src/Probability/FixedWeight.agda) works with binary vectors $v:\mathrm{Fin}\,n\to\mathrm{Bool}$ and their enumeration `vectors n`, a list of all $2^n$ vectors. Let $A$ have $a$ ones and $m$ zeros.

| Agda | Statement |
|---|---|
| `hypergeometric` | $\lvert\{v : \lvert v\rvert=j+k,\ \lvert A\wedge v\rvert=j\}\rvert=\binom aj\binom mk$ |
| `fixed-weight-count` | there are $\binom nb$ vectors of weight $b$ |
| `by-common` | partition by the overlap: $\lvert\{v:\lvert v\rvert=b,\ f(\lvert A\wedge v\rvert)\}\rvert=\sum_{j\le b}[f(j)]\,\lvert\{v:\lvert v\rvert=b,\ \lvert A\wedge v\rvert=j\}\rvert$ |
| `odd-overlap` | $\lvert\{v:\lvert v\rvert=b,\ \lvert A\wedge v\rvert\text{ odd}\}\rvert=\sum_{j\le b,\ j\text{ odd}}\binom aj\binom m{b-j}$ |
| `choose≡C` | the Pascal-recursive `choose` agrees with stdlib's `_C_` |

So for $v$ uniform among vectors of weight $b$, $\Pr[\lvert A\cap v\rvert=j]=\binom aj\binom{n-a}{b-j}/\binom nb$. The proofs split on the first coordinate and use Pascal's rule; they do not enumerate. The right-hand sides are binomial sums that can be evaluated for cryptographic $n$. [Probability/Examples.agda](src/Probability/Examples.agda) checks the counts for $n=6$, $a=b=3$ against the enumeration by `refl`.

[Colours.agda](src/Probability/Colours.agda) proves the multivariate hypergeometric count: for a colouring of the coordinates with colour classes of sizes $s_c$, the number of vectors with exactly $\kappa_c$ ones of colour $c$ for every $c$ is $\prod_c\binom{s_c}{\kappa_c}$ (`colours`; N. L. Johnson, S. Kotz, N. Balakrishnan, *Discrete Multivariate Distributions*, Wiley 1997, Ch. 39). The proof is induction on the length with Pascal's rule at the colour of the first coordinate (`prod-pascal`). Two masks $A,B$ give four colours, so the joint law of $(\lvert v\wedge A\rvert,\lvert v\wedge B\rvert)$ depends only on the four region sizes. `Examples.ColourExample` checks a case by enumeration.

[PairOverlap.agda](src/Probability/PairOverlap.agda) gives the joint law of two overlaps. Masks $A,B$ split the coordinates into regions $A\wedge B$, $A\wedge\neg B$, $\neg A\wedge B$, $\neg A\wedge\neg B$ of sizes $s_0,\dots,s_3$, and for any property $G$, `pair-law` states $\#\{v:\lvert v\rvert=w,\ G(\lvert v\wedge A\rvert,\lvert v\wedge B\rvert)\}=\sum_{i\le s_0}\sum_{j\le s_1}\sum_{k\le s_2}[G(i+j,i+k)]\,[i+j+k\le w]\binom{s_0}i\binom{s_1}j\binom{s_2}k\binom{s_3}{w-i-j-k}$. The proof conditions on the region counts (`condition`) and applies `colours`. `weight-parts`, `common-A`, `common-B` and `region₀` express $\lvert v\rvert$, the overlaps and $s_0=\lvert A\wedge B\rvert$ through the regions. `Examples.PairOverlapExample` checks a case by enumeration.

[ParityMonotone.agda](src/Probability/ParityMonotone.agda) proves that the hypergeometric parity $\tilde p(n;A,B)=\sum_{\ell\text{ odd}}\binom A\ell\binom{n-A}{B-\ell}/\binom nB$ (`FixedWeight.odd-overlap`) strictly decreases in $n$ when $1\le A$, $1\le B$ and $AB\le n$ (`parity-decreasing`). This is the step behind Theorem 6 of ePrint [2026/461](https://eprint.iacr.org/2026/461). Each term decreases iff $(A-\ell)(B-\ell)<(n+1-A-B+\ell)\,\ell$, equivalently $AB<(n+1)\ell$ (`term-decreasing`), by the absorption identity $(j+1)\binom{k+j+1}k=(k+j+1)\binom{k+j}k$ (`absorb`). The condition cannot be weakened to $n\ge A+B$: `increases-6` gives $\tilde p(7;2,4)>\tilde p(6;2,4)$.

[ParityBias.agda](src/Probability/ParityBias.agda) studies the bias $b(n;A,B)=1-2\tilde p(n;A,B)$. An odd overlap is nonempty (`odd-plus-empty`), and $\Pr[X\ge1]\le E[X]=AB/n$ (`nonempty-bound`, by telescoping Pascal's rule and absorption). Hence $\tilde p<1/2$ when $2AB<n$ (`bias-positive`), and then $b(n;A,B)<b(n+1;A,B)$ (`bias-increasing`, from `parity-decreasing`). `theorem-6` is Theorem 6 of ePrint 2026/461 with explicit hypotheses. If all weights are $\ge1$, $2w_xw_{r_2}<n$, $2w_yw_{r_1}<n$ and $2w_e<n$, then $b_Ub_Vb_W$ strictly increases from $n$ to $n+1$, where $b_W=1-2w_e/n$. By the piling-up lemma (`Parity.piling-up`), the coordinate probability $(1-b_Ub_Vb_W)/2$ of $e'=xr_2+r_1y+e$ therefore strictly decreases. The HQC parameter sets satisfy these hypotheses.

[Krawtchouk.agda](src/Probability/Krawtchouk.agda) defines the signed overlap count $K(A,m,B)=\sum_{\lvert v\rvert=B}(-1)^{\lvert x\wedge v\rvert}$ for a weight-$A$ word $x$ of length $n=A+m$. This is the coefficient of $z^B$ in $(1-z)^A(1+z)^m$. `three-term` proves $(B+2)K_{B+2}-BK_B=(m-A)K_{B+1}-(m+A)K_B$, and `K-bias` proves $K=\binom nB-2\cdot$`odd-terms` (MacWilliams–Sloane, Ch. 5, §7).

[Redistribution.agda](src/Probability/Redistribution.agda) repairs Theorem 5 of ePrint 2026/461. `decay` proves $B D_B+(n-B+2)D_{B-2}=(n-2A)D_{B-1}$ for the bias numerators $D$. `step` proves that if $2AB<n$, $2(W+2)\le n$ and $(n-2A)^2(n-2W)<(n-B+1)^2(n-2W-4)$, then moving one unit of weight from each of $r_1,r_2$ to $e$, i.e. $(B,W)\mapsto(B-1,W+2)$, strictly lowers the coordinate probability $(1-b_B^2(1-2W/n))/2$. `hqc-128`, `hqc-192` and `hqc-256` verify these hypotheses at every step $\delta<w_r-w_x$.

[Shells.agda](src/Probability/Shells.agda) derives two counts from `overlap-law` and `hypergeometric`. `sum-law`: for fixed $u$ with $\lvert u\rvert=s$, the number of $v$ with $\lvert v\rvert=b$ and $\lvert u+v\rvert=w$ over $\mathbb F_2$ is $\sum_{j\le b,\ s+b=w+2j}\binom sj\binom{n-s}{b-j}$ (via `weight-xor`: $\lvert u+v\rvert+2\lvert u\wedge v\rvert=\lvert u\rvert+\lvert v\rvert$). It depends on $u$ only through $s$, so the sum of a radial vector and an independent uniform weight-$b$ vector is radial. `truncation-law`: among vectors of length $c+m$ and weight $j+k$, exactly $\binom cj\binom mk$ have weight $j$ on the first $c$ coordinates, so truncating a radial vector gives a radial vector. These are the weight identities behind Proposition 1 and Lemma 3 of Bitzer et al., [ePrint 2025/2259](https://eprint.iacr.org/2025/2259), and hold for every radial noise model, not only the paper's Model 2.

[BinarySums.agda](src/Probability/BinarySums.agda) sums a function over all $2^n$ words in a commutative semiring, and proves that this sum respects equality and is linear.

[WordSums.agda](src/Probability/WordSums.agda) sums a function $f$ over all $2^n$ words. If $f$ gives equal values on pointwise equal words, the sum can be split on any coordinate (`sum-at`) and is invariant under any permutation $\pi$ of the coordinates: $\sum_v f(v\circ\pi)=\sum_v f(v)$ (`sum-permute`; `count-permute` for event counts). The proof writes $\pi$ as "send $0$ to $\pi(0)$, then permute the rest" (stdlib `insert-remove`) and splits the sum at $\pi(0)$. `weight-permute` above is the one-word statement; `count-permute` is the statement about the uniform distribution on words, used in agda-hqc to show that multiplying coordinates by a unit preserves laws of cyclic statistics.

[Descents.agda](src/Probability/Descents.agda) counts descents, positions $t<n-1$ with $v_t=1$ and $v_{t+1}=0$. `starting-zero`: among words of length $w+r+1$ that start with $0$ and have $w$ ones, exactly $\binom wj\binom rj$ have $j$ descents. Appending a $1$ gives $j+1$ runs of ones and $j+1$ runs of zeros, so this is the classical count of compositions of $w+1$ and $r+1$ into $j+1$ positive parts. The proof removes the first letter (`starting-recursion`, a transfer recursion on the first letter) and solves the recursion with Pascal's rule (`zero-closed`, `one-closed`).

[WordMoments.agda](src/Probability/WordMoments.agda) collects the identities behind second moments of weights. For bits, $2[p\wedge q]+[p\oplus q]=[p]+[q]$ (`pair-indicator`); for words, $|u\oplus v|+2|u\wedge v|=|u|+|v|$ (`xor-weight`) and $|v|^2=\sum_i\sum_j[v_i\wedge v_j]$ (`weight-square`). The parity of $|u\wedge r|+|v\wedge r|$ is the parity of $|(u\oplus v)\wedge r|$ (`odd-common-xor`), and the number of weight-$b$ words with odd overlap with a word of weight $m$ is $\sum_{j\text{ odd}}\binom mj\binom{n-m}{b-j}$ (`odd-count`, `odd-overlap′`). `pair-count` is the counting form of `pair-indicator`. `same-sums`: if two bounded statistics have the same value counts, every function of them has the same sum.

[Characters.agda](src/Probability/Characters.agda) works with characters $\chi(p)=\sum_x(-1)^{[p(x)]}$ of events over a finite sample list, so that $\chi(p)+2\#\{p\}=\#xs$ (`χ-count`). Independent bits multiply characters: on a product of sample lists, $\chi(p(s)\oplus q(t))=\chi(p)\chi(q)$ (`xor-character`). For a random word $f$, `first-character` gives $2\sum_x\lvert f(x)\rvert=\sum_i(\#xs-\chi(f_i))$. `second-character` gives $4\sum_x\lvert f(x)\rvert^2=\sum_{i,j}(\#xs-\chi(f_i)-\chi(f_j)+\chi(f_i\oplus f_j))$. Together, the variance of the weight of a sum of independent random words is determined by the single and pair characters of the summands. `χ-cartesian`, `count-filterᵇ` and `totalℤ-affine` compute characters over products of filtered sample lists, such as words of fixed weight.

[ListTotals.agda](src/Probability/ListTotals.agda) gives the list laws of natural-number totals $\sum_{x\in xs}g(x)$: over concatenations, maps, Cartesian products (`total-cartesian`: $\sum_{xs\times ys}=\sum_x\sum_y$) and filtered lists (`total-filterᵇ`); constants factor out (`total-scale`). `total-gated` evaluates a gated sum whose gated terms are all equal to $c$ as $\#\{q\}\cdot c$.

[SamplerTransfer.agda](src/Probability/SamplerTransfer.agda) moves event bounds from uniform samples to approximate samplers. A sampler maps seeds (with a sum over seeds, `Summation`) to a finite set with an exact enumeration (`Enumeration`). If $\#\{s:f(s)=x\}\le u(x)$ for every $x$, then $\sum_sg(f(s))\le\sum_xu(x)g(x)$ for every $g\ge0$ (`Transfer.transfer`). Sums and enumerations are closed under products (`product-sum`, `pairs`), and dominations of independent samplers multiply (`product-bound`). `FloydTriple.triple` applies this to three independent Floyd–Lemire samples with the bound $u(S)=\prod\tau\cdot[|S|=k]\cdot k!$ of `FloydLemire.sample-upper`. `choose-falling` proves $\binom{k+r}k\,k!=\prod_{M=r+1}^{r+k}M$ from the absorption identity $(k+1)\binom{n+1}{k+1}=(n+1)\binom nk$ (`choose-absorb`).

## Finite setoids and double counting

[Finite.agda](src/Probability/Finite.agda) defines a finite setoid as a list of elements in which every element is equivalent to exactly one listed element, together with a decision procedure for the equivalence (`Finite`). Sums are list totals of functions that respect the equivalence. For a map $f:A\to B$, the fibre size $N_f(b)=\#\{a:f(a)\approx b\}$ gives the change of variables $\sum_a g(f(a))=\sum_b N_f(b)\,g(b)$ (`Map.sum-fibres`). If all fibres have $c$ elements, then $\sum_a g(f(a))=c\sum_b g(b)$ (`Map.uniform`). An injective map has one preimage over every point it hits (`Map.Injective.fibre-at`). Between finite setoids of the same size it hits every point exactly once (`Map.Injective.bijective`), by the pigeonhole principle in its counting form: fibre sizes at most 1 that sum to $|B|$ are all 1 (`squeeze`). Instances: `fin n`, vectors of a finite setoid under pointwise equivalence (`vectors`, with $\sum_{x\mathbin{::}v}g=\sum_x\sum_vg(x\mathbin{::}v)$ by `sum-cons` $q^k$ elements by `vectors-size`, and independent coordinates: $\sum_v\prod_jg_j(v_j)=\prod_j\sum_xg_j(x)$ by `sum-product`), and the same elements under an equivalent relation (`reequate`).

## Stochastic dominance

[Dominance.agda](src/Probability/Dominance.agda) works with weights $p,p'$ on a list of states and a relation $\sqsubseteq$. $p'$ dominates $p$ (`Dominated`) if every upward-closed event has at least as much $p'$-mass. Then $E_p[g]\le E_{p'}[g]$ for every monotone $g\ge0$ (`dominance`), by the layer-cake identity $g(x)=\sum_{c<B}[c<g(x)]$ (`layer-cake`), whose layers are upward closed. For independent coordinates (`Coordinates.E⃗`, iterated expectation), replacing each coordinate law by a dominating one can only raise the expectation of a function monotone in each coordinate (`Coordinates.hybrid`); the proof swaps one coordinate at a time, using Fubini (`E⃗-mix`). Monotonicity under replacing any single coordinate suffices (`coordinatewise`). On a total preorder the upward-closed events are thresholds $\{x:\sigma\sqsubseteq x\}$, so the threshold inequalities suffice (`Chain.thresholds`). References: Shaked and Shanthikumar, *Stochastic Orders* (Springer 2007, [doi:10.1007/978-0-387-34675-5](https://doi.org/10.1007/978-0-387-34675-5)), Sections 1.A and 6.B. The hybrid argument is the proof of Proposition 6 of [ePrint 2026/656](https://eprint.iacr.org/2026/656).

## Matrices

[Matrix/Base.agda](src/Matrix/Base.agda) represents an $m\times n$ matrix over a semiring as a function `Fin m → Fin n → Carrier`, with entrywise equality `_≋_`, the product `_·_`, the identity `I` (Kronecker delta by recursion on both indices) and the transpose. `·-assoc`, `·-identityˡ` and `·-identityʳ` are the monoid laws of the product; the proofs use the standard library's `∑-comm` and `*-distribˡ-sum`. [Matrix/Ring.agda](src/Matrix/Ring.agda) adds `sum-neg` for rings. Kernels are matrices, so the monad laws of `_>>=_` are these laws. [Matrix/Identity.agda](src/Matrix/Identity.agda) proves that `I` is symmetric (`I-sym`), so that it also selects from the other index: $\sum_i\delta_{ij}f_i=f_j$ (`delta-leftᵀ`).

## Verification

```sh
agda src/Probability/Everything.agda
```

checks every module.

## Design decisions

- **Matrices live here.** Kernels are matrices, and `Matrix.Base` and `Matrix.Ring` need only the standard library. agda-math, which builds integer normal forms and lattice reduction on these matrices, depends on this library. Copying the modules would duplicate the matrix laws, and a separate matrix library is a repository split that has not been decided.
- **Weights, not distributions, are primitive.** Expectation, bind and the order bounds hold for any (ordered) commutative semiring. So one proof serves counting with ℕ and probability with ℚ. Normalization is a separate record (`Probability.Rational.Distribution`).
- **Events are Boolean-valued.** `Pr w A = E w (indicator ∘ A)` keeps events decidable and computable.

[Probability/Simulation.agda](src/Probability/Simulation.agda): if $\mathrm{real}(x)\,R\le c\,\mathrm{ref}(x)\,D$ for every outcome (totals $D$, $R$), then $\Pr_{\mathrm{real}}(E)\le c\Pr_{\mathrm{ref}}(E)$ for every event (`transfer-mult`); factors multiply (`compose`). With domination only on a good set $G$, $\Pr_{\mathrm{real}}(E)\le c\Pr_{\mathrm{ref}}(E)+\Pr_{\mathrm{real}}(\neg G)$ (`transfer-mixed`); such bounds compose as $C_1C_2$ with error $\varepsilon_1+C_1\varepsilon_2$ (`compose-mixed`). With pairwise disjoint acceptance tests, successful first-match searches are counted slot by slot (`FirstMatch.successes`).
[Probability/XorKernel.agda](src/Probability/XorKernel.agda): for any fixed word $A$, the uniform weight-$b$ words $v$ with $|A\oplus v|=z$ number $\sum_{j:\,|A|+b=z+2j}\binom{|A|}{j}\binom{n-|A|}{b-j}$ (`xor-kernel`). One operand uniform given its weight suffices for the hypergeometric weight transition; this corrects Proposition 5 of ePrint 2026/795.
[Probability/FirstFailure.agda](src/Probability/FirstFailure.agda) proves, for any finite law, $\Pr[\forall i\,(A_i\lor B_i)]\le\Pr[\forall i\,A_i]+\sum_i\Pr[A_0\land\dots\land A_{i-1}\land B_i]$ (`first-failure`): on the left event either all $A_i$ hold or there is a first $i$ with $A_i$ false, and then $B_i$ holds. The $i$-th term is $\Pr[B_i]$ under the weights restricted to the prefix (`chain`). This is the decomposition behind `PQSB.shared_bound` (PQSB, `pqsb-lean/PQSB/Shared.lean`); no independence is assumed.
[Probability/Occupancy.agda](src/Probability/Occupancy.agda): among $r$-tuples over a list, those with every entry in an event number $\mathrm{count}^r$ (`all-tuples`). For FORS trees of $t$ leaves, $q$ uniform indices avoid a fixed leaf in $(t-1)^q$ cases (`avoid`), and $\sum_\ell\#\{s:\ell\notin s\}=t(t-1)^q$ (`uncovered`): a fresh uniform leaf is covered with probability $1-(1-1/t)^q$. The product over $k$ independent trees, $(1-(1-1/t)^q)^k$, is the FORS term of SPHINCS+ (Bernstein et al., CCS 2019; Hülsing and Kudinov, ePrint 2022/346); the reindexing of digests into per-tree sequences is not formalized. Uniform digests idealize the hash function.

[Probability/Injective.agda](src/Probability/Injective.agda): the $q$-tuples over $\{0,\dots,N-1\}$ with distinct entries number $(N)_q=N(N-1)\cdots(N-q+1)$ (`injective-count`), so $q$ uniform values collide with probability $1-(N)_q/N^q$; a duplicate-free list of length $q$ leaves $N-q$ values outside it (`outside`).

[Probability/Coverage.agda](src/Probability/Coverage.agda): for independent selections from populations $I_i$ with disclosed sets $A_i$, the selections disclosed in every coordinate number $\prod_i |A_i\cap I_i|$ (`all-disclosed`), i.e. $\Pr=\prod_i |A_i|/t_i$ (FIPS 205 FORS; Hülsing and Kudinov, ePrint 2022/346). Independence is the product structure of the sample space.
[Probability/Games.agda](src/Probability/Games.agda): if two games agree on all coins where `bad` fails, $\Pr[G_0]\le\Pr[G_1]+\Pr[\mathit{bad}]$ (`until-bad`, the fundamental lemma of game playing of Bellare and Rogaway, EUROCRYPT 2006). Chains of hops add their losses (`hops`). If success implies one of several opportunity events, $\Pr[\text{success}]\le\min(W,\sum_i\Pr[E_i])$ (`union-bound`, `trivial-bound`); PQSB `Strategy.search_bound` is the case of $Q+1$ opportunities with equal bounds.
[Probability/Quantifiers.agda](src/Probability/Quantifiers.agda): for a failure probability $p(k,m)$ over finite uniform keys and messages, $E_kE_m p\le\max_m E_k p\le E_k\max_m p$ (`average≤max-average`, `max-average≤average-max`), both strict in small examples. HQC v5.1 Definition 6.2.1 and Theorem 6.4 use the largest quantity.
## Adaptive random-oracle search

[Probability/RandomOracle.agda](src/Probability/RandomOracle.agda) bounds adaptive search against a lazily sampled random function. A strategy is a finite decision tree of queries ending in an output label; a fresh query draws its answer uniformly from a list `ys`, a repeated query returns the stored answer. If every label accepts at most $a$ answers, the tapes on which some fresh queried or output label accepts number at most $(\mathrm{depth}+1)\,a\,|ys|^e$ out of $|ys|^{e+1}$ (`search-bound`): probability at most $(Q+1)a/|ys|$ for $Q$ queries. This is the lazy-sampling form of `PQSB.Strategy.search_bound` (PQSB, `pqsb-lean/PQSB/Search.lean`); it is a classical random-oracle statement. [RandomOracleExample.agda](src/Probability/RandomOracleExample.agda): 37 of 64 tapes, bound 48.

[Probability/LazySampling.agda](src/Probability/LazySampling.agda): a lazily sampled random oracle, answering fresh queries from a table $H$ and repeated ones from its record, returns the same output as the eager oracle $H$ on every adaptive strategy, provided the record agrees with $H$ (`lazy≡eager`). Averaging over uniform $H$ gives equal output laws (lazy sampling, Bellare and Rogaway, EUROCRYPT 2006).
[Probability/Work.agda](src/Probability/Work.agda): for trials succeeding in $s$ of $N=s+f$ cases, run until the first success but at most $n$ times, `geometric` proves $s\sum_{t<n}f^tN^{n-1-t}+f^n=N^n$, the integer form of $\theta\sum_{t<n}(1-\theta)^t=1-(1-\theta)^n$. Hence the expected cost of at most $n$ trials of cost $c$ is at most $c/\theta$ (`work-bound`), and all $n$ trials fail with probability $(1-\theta)^n$. Finite truncations replace the infinite sum of `PQSB.expectedWork_eq` (PQSB, `pqsb-lean/PQSB/Work.lean`).
[Probability/Multiset.agda](src/Probability/Multiset.agda): lists with equal multiplicities have equal totals (`reorder`, `reorder-count`), so sums are invariant under any reordering. Corollaries: reindexing along a map (`reorder-map`), two enumerations of a type (`enumeration`), and transport along a bijection between enumerated types (`bijection`), the finite counterpart of Mathlib's `Finset.sum_bij`.

## Origins

Lean code, papers and textbooks behind each module are in the Origin column of the [theorem index](docs/THEOREM-INDEX.md).

## Product measures and sampling without replacement

| Module | Result |
|---|---|
| [`Probability.ProductMoments`](src/Probability/ProductMoments.agda), [`Probability.ProductChebyshev`](src/Probability/ProductChebyshev.agda) | Moments, variance and Chebyshev's inequality for a product measure on subsets, in integers without division. |
| [`Arithmetic.HypergeometricChernoff`](src/Arithmetic/HypergeometricChernoff.agda) | Chernoff-type bounds for sampling without replacement, in integers. |
| [`Arithmetic.GeometricSizing`](src/Arithmetic/GeometricSizing.agda) | Upper bounds for Σ (2i+1)^e x^(2i+1), e = 0, 1, 2, with denominators cleared. |
| [`Arithmetic.CubeBasics`](src/Arithmetic/CubeBasics.agda) | The Boolean cube: coordinate flips, edges and Hamming distance. |
