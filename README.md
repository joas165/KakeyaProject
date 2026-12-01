# KakeyaProject

The current manuscript is [KakeyaNinety148](Tex-files/KakeyaNinety148.tex). The corresponding Lean module constructs disjoint measurable cells from a finite equal-radius ball cover. Intersecting the greedy gains with those cells preserves their captured mass. Each positive-mass piece supplies a representative point and exactly $q$ tubes through that point. The incidence second moment then bounds the number of retained tube–ball pairs directly. [Ninety148GlobalVitali.lean](Kakeya/Ninety148GlobalVitali.lean)

Import `Kakeya.Ninety148GlobalVitali` to use this route independently of the earlier Hall development.

The conditional endpoints `logarithmic_squared_moment_of_global_vitali` and `logarithmic_squared_norm_of_global_vitali` give bounds of order $(\log(2N))^2$ for the $p$-th moment and $(\log(2N))^{2/p}$ for the norm with $p=n/(n-1)$. Their inputs include the finite ball cover or its resulting cells, greedy mass capture, localized piece volume, and total incidence overlap. The overlap hypothesis includes distinct labels attached to the same global ball. The manuscript's cylinder packing argument assumes a disjoint cylinder per retained label, so applying it to these pairs requires an additional argument controlling the multiplicity of labels per ball and relating the balls to the cylinders.

## Earlier distance estimates

[Ninety146ShortDistance.lean](Kakeya/Ninety146ShortDistance.lean) proves the manuscript's short-distance cylinder count and its incidence-overlap bound as `short_distance_cylinder_count` and `short_distance_incidence_overlap`.

The conditional endpoint in [Ninety139Endpoint.lean](Kakeya/Ninety139Endpoint.lean) is `TubeFamily.logarithmic_squared_norm_bound_of_distance_split`. It uses cutoff separation, pairwise overlap and counting bounds, and a logarithmic budget on the regular retained pieces at the large dyadic levels. Applying this result unconditionally would require deriving these hypotheses for those pieces from the tube-family assumptions.

## Earlier endpoint

The conditional logarithmic endpoint from *KakeyaNinety125* is also available. At each large dyadic level, let $R$ be the regular retained labels and let $I_i$ be the original tubes incident to label $i$. Write $R_c$ for the labels with parent $c$.

```math
d(\ell)=\#\{i\in R:\ell\in I_i\}, \qquad
d_c(\ell)=\#\{i\in R_c:\ell\in I_i\}.
```

The hypothesis `TubeFamily.MaxDegreeApplication` assumes

```math
d(\ell)\le\max_{1\le c\le N} d_c(\ell)
```

for every original tube at levels with $q\ge 8$ and ball radius at most $1$. Thus whenever $k\le d(\ell)$ the maximum is at least $k$, and the remainder in the manuscript is empty.

A maximizing parent accounts for every label incident to $\ell$, since its incident labels form a subset of the global incident labels with equal cardinality. Consequently the global ordered tail at $i$ equals the ordered tail along the parent of $i$. The existing fixed-parent angular estimate then applies directly.

The endpoint proof uses this estimate to count the regular pieces, adds the exceptional-piece budget, and sums the dyadic mass bounds. For a tube family with parameter $A$, dimension $n=d+2\ge3$, $N\ge2$, and $p=n/(n-1)$, the conclusion is

```math
\left\|\sum_{\ell=1}^{N}\mathbf 1_{T_\ell^\delta}\right\|_{L^p}
\le C(n,A)(\log N)^{1/p}.
```

Lemma 4.9 and equation (8) are proved by `orderedTail_sum_eq_weighted_degrees`. The proof counts the ordered label pairs incident to each original tube and sums their multiplicity weights.

The degree comparison, remainder identity, tail equality and endpoint theorem are in [Ninety125MaxDegree.lean](Kakeya/Ninety125MaxDegree.lean). The branch endpoint is `TubeFamily.logarithmic_norm_bound_of_maxDegree`.

## Build and audit

The project pins Lean 4.35.0. Run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The [audit](Audit.lean) prints the axiom dependencies of the endpoints and the distance estimates.
