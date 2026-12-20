# Exact decoupling of a locally flagged state

[Main results](../README.md) · [Operational equality](../Decoupling/LOCC/FlagAchievability.lean) · [Asymptotic rates](../Decoupling/LOCC/FlaggedDeviationPrinciples.lean)

## The finite-block formula

For $\omega_p=p\Phi_2+(1-p)\lvert22\rangle\langle22\rvert$ on two qutrits and $0<p<1$,
write $P_j=\binom nj p^j(1-p)^{n-j}$ and $f_{jk}=\min\lbrace 1,2^{j+b-k}\rbrace$, and let
$\mathcal D_n$ be the probability simplex on $\lbrace 0,\dots,n\rbrace$.

$$
e_n(b;\omega_p)=
2\sum_{j=0}^{n}P_j
\left[1-\max_{q\in\mathcal D_n}\sum_{k=0}^{n}\min\lbrace P_k,f_{jk}q_k\rbrace\right].
$$

A greedy allocation attains the maximum. For independent
$J,K\sim\mathrm{Bin}(n,p)$ and every integer $s\ge1$,

$$
2(1-2^{-s})\,\Pr\lbrace K-J\ge b+s\rbrace
\;\le\; e_n(b;\omega_p)\;\le\; 2\,\Pr\lbrace K-J>b\rbrace.
$$

In particular $e_n(b;\omega_p)=0$ exactly when $b\ge n$, and for
$b_n/\sqrt n\to u$ the error tends to
$2\bigl[1-\Phi_{\mathrm G}\bigl(u/\sqrt{2v}\bigr)\bigr]$ with $v=p(1-p)$,
which is $\mathrm{erfc}(u)$ at $p=\tfrac12$. The moderate- and
large-deviation rates of Corollary `sm:cor:rates` follow from the same
sandwich in [FlaggedDeviationPrinciples](../Decoupling/LOCC/FlaggedDeviationPrinciples.lean).

## Why the bounds agree

The model is exactly solvable because the local flags make the number of input
Bell pairs something the two laboratories can simply read off. The optimization reduces to distributing output mass over counts $k$ for each input count $j$. With $j+b$ Bell pairs the output has Schmidt number at most
$2^{j+b}$, so it can place at most the gain $f_{jk}$ of its sector mass on a
target string of $k$ pairs. That single inequality turns the converse into a
reflection test and a finite linear program. For achievability the
laboratories read the input flags, draw an output flag string from the greedy
solution of that program, route their physical Bell pairs into the flagged
output positions, and fill the remaining flagged positions with random diagonal
product states that both of them know, which dephases those slots. The two
bounds meet in an equality that holds for every $n$, $b$ and $p$, not only
asymptotically.

```mermaid
flowchart LR
  IN["Flagged input<br/>ω_p^⊗n with b physical Bell pairs"]:::phys
  subgraph CONV["Converse — lower bound on the error"]
    direction TB
    C1["Schmidt-class closure<br/>LOCC cannot raise the Schmidt number"]
    C2["Gain bound<br/>ray weight ≤ f_jk · sector mass"]
    C3["Reflection test<br/>2(1 − Σ_y min) ≤ ‖·‖₁"]
    C4["Linear program<br/>Σ_y min ≤ conditionalOptimum"]
    C1 --> C2
    C2 --> C3
    C3 --> C4
  end
  subgraph ACH["Achievability — upper bound on the error"]
    direction TB
    A1["Greedy optimizer<br/>water-filling law q"]
    A2["Flag instrument and routing<br/>min(j+b, k) pairs into flagged slots"]
    A3["Dephasing by shared randomness"]
    A4["Sector-state estimate<br/>‖mixture − target‖₁ ≤ 2(1 − Σ_k f_jk q_k)"]
    A1 --> A2
    A2 --> A3
    A3 --> A4
  end
  IN --> C1
  IN --> A1
  C4 --> EQ["Exact equality<br/>e_n(b; ω_p) = flaggedError n p b"]:::done
  A4 --> EQ
  EQ --> TAIL["Tail sandwich"]:::done
  TAIL --> LIM["CLT · threshold · tail rates"]:::done
  classDef phys fill:#e8eaf6,stroke:#5c6bc0,color:#1a237e;
  classDef done fill:#d7f5e0,stroke:#2f855a,color:#1a3d2b;
```

**Key lemmas.** Notation: $e_n^{\mathrm{var}}(b)$ is the right-hand side of
the variational formula; $\lvert\phi_x\rangle$ is the flagged pure string with
Bell pairs at the positions where $x_i=1$; $\Pi_y$ projects onto the sector in
which both laboratories read the flag string $y$; $\mathcal S_D$ is the cone of
nonnegative combinations of states with Schmidt rank at most $D$; $\sigma_y^S$
and $\tau_y$ are the output and target sector states for a set
$S\subseteq\lbrace i:y_i=1\rbrace$ of flagged positions with $\lvert S\rvert=\min\lbrace j+b,\lvert y\rvert\rbrace$.

| Lemma | Lean | Role |
|---|---|---|
| $X=\sum_i c_i\lvert v_i\rangle\langle v_i\rvert$, $c_i\ge0$, $\mathrm{SN}(v_i)\le D$ $\Longrightarrow$ $\Lambda(X)=\sum_j c'_j\lvert v'_j\rangle\langle v'_j\rvert$, $c'_j\ge0$, $\mathrm{SN}(v'_j)\le D$ for every adaptive LOCC channel $\Lambda$ | `MultiRoundLOCC.schmidtClass_realization` | LOCC cannot raise the Schmidt number |
| $\Lambda\bigl(\lvert\phi_x\rangle\langle\phi_x\rvert\otimes\Phi_2^{\otimes b}\bigr)\in\mathcal S_{2^{\lvert x\rvert+b}}$ for every protocol with $b$ physical Bell pairs | `effectiveChannel_flagged_schmidtClass` | the flags fix the Schmidt budget of every output |
| $\langle\phi_y\rvert X\lvert\phi_y\rangle\le f_{jk}\,\mathrm{Tr}(\Pi_yX)$ for $X\in\mathcal S_{2^{j+b}}$, $k=\lvert y\rvert$ | `rayWeight_le_gain_of_schmidtClass` | the gain: the largest overlap a rank $2^{j+b}$ output can have with a $k$-pair target |
| $2\bigl[1-\sum_y\min\lbrace w_y,\langle\phi_y\rvert X\lvert\phi_y\rangle\rbrace\bigr]\le\lVert X-Y\rVert_1$ for an orthonormal family with $w_y=\langle\phi_y\rvert Y\lvert\phi_y\rangle$, $\sum_y w_y=1$ | `two_mul_one_sub_sum_min_rayWeight_le_traceNorm` | reflection test: ray deficits give a trace-norm lower bound |
| $e_n^{\mathrm{var}}(b)\le e_n(b;\omega_p)$ | `flaggedError_le_iidOperationalError` | converse half of Theorem `sm:thm:flag` |
| $\exists\,S\simeq T_{\mathrm{in}}\sqcup T_{\mathrm{res}}$ with $S\subseteq\lbrace i:y_i=1\rbrace$, $T_{\mathrm{in}}\subseteq\lbrace t:x_t=1\rbrace$, $T_{\mathrm{res}}\subseteq\lbrace 1,\dots,b\rbrace$ and $\lvert S\rvert=\min\lbrace \lvert x\rvert+b,\lvert y\rvert\rbrace$ | `exists_Routing` | routes exactly $\min(j+b,k)$ Bell pairs into the flagged output slots |
| $0\le\sigma_y^S-f_{jk}\tau_y$ and $\mathrm{Tr}(\sigma_y^S-f_{jk}\tau_y)=1-f_{jk}$ | `sectorOutput2_sub_gain` | the output sector attains the gain exactly |
| $\bigl\lVert\sum_y\frac{q_{\lvert y\rvert}}{\binom{n}{\lvert y\rvert}}\sigma_y^{S_y}-\sum_y p^{\lvert y\rvert}(1-p)^{n-\lvert y\rvert}\tau_y\bigr\rVert_1\le 2\bigl[1-\sum_{k=0}^n f_{jk}q_k\bigr]$ for $q\in\mathcal D_n$ with $f_{jk}q_k\le P_k$ | `traceNorm_sum_sectorOutput2_sub_target2_le` | error of the routed, dephased mixture at input count $j$ |
| $\max_{q\in\mathcal D_n}\sum_k\min\lbrace P_k,f_{jk}q_k\rbrace=\sum_k\min\lbrace P_k,f_{jk}q_k^{\mathrm{greedy}}\rbrace=\sum_k f_{jk}q_k^{\mathrm{greedy}}$ | `conditionalOptimum_eq_greedyAllocation` | the optimizer: fill counts in increasing order up to capacity $P_k/f_{jk}$ |
| $e_n(b;\omega_p)\le e_n^{\mathrm{var}}(b)$ | `iidOperationalError_le_flaggedError` | achievability half; with the converse row it gives `iidOperationalError_eq_flaggedError` |

<details>
<summary>Where the Lean proof differs from the paper</summary>

- The dephasing of the non-Bell flagged slots uses shared randomness (a uniform
  bit string broadcast by Alice), not a Pauli twirl; the averaged state is the
  same.
- The reflection test reflects through the individual rays on which the output
  is deficient, rather than through the count projectors.
- The missing sector mass in the converse is added at count zero; the paper
  says "any coordinate".
- The central-limit squeeze uses the offset $\lfloor\sqrt{\lfloor\sqrt n\rfloor}\rfloor$
  where the paper uses $\lceil n^{1/4}\rceil$.
- The Gaussian limit is stated with the standard normal CDF;
  $\mathrm{erfc}$ is not defined in the library.

</details>
