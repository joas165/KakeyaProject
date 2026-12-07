# KakeyaProject

The current manuscript is KakeyaNinety160. Import `Kakeya.Ninety159Endpoint` for `Kakeya.Ninety159.logarithmic_squared_norm_of_tube_family_of_full_shells`. In the project's unit-tube model, the theorem gives a conditional Lebesgue $L^p$ bound of order $(\ln N)^{2/p}$ with $p=n/(n-1)$ and $N\ge2$. [Manuscript](Tex-files/KakeyaNinety160.tex), [Ninety159Endpoint.lean](Kakeya/Ninety159Endpoint.lean)

Each exact membership piece fits in a cylinder cut from an original tube. At level $q$, the axial length is $\rho=C_\rho q^{-1/(n-1)}$ and the volume is bounded by a dimensional constant times $\rho\delta^{n-1}$. A cover can assign several exact pieces to one cylinder. Each occupied cylinder has a representative in an assigned piece. [Ninety159Cylinders.lean](Kakeya/Ninety159Cylinders.lean)

When $N^2\delta^{n-1}>1$, the endpoint assumes globally $\delta$-separated representatives and separation at the radius of every contributing shell. Step 8 estimates $[\delta,b)$, with cutoff $b=\min(\rho,C\delta q^{1/(n-1)})$. The same dyadic packing and multiplicity bound control the middle interval $[\max(\delta,b),\rho)$ because at most $O(\log N)$ doublings of $\delta$ reach $\rho$. Step 9 estimates $[\rho,\infty)$. For $N^2\delta^{n-1}\le1$, total tube volume and the pointwise multiplicity bound give the endpoint directly. [Ninety159Shells.lean](Kakeya/Ninety159Shells.lean), [Ninety159Middle.lean](Kakeya/Ninety159Middle.lean), [Ninety159Endpoint.lean](Kakeya/Ninety159Endpoint.lean)

Use `logarithmic_squared_norm_of_tube_family` to supply a middle overlap budget directly. The project also proves the metric doubling and Euclidean annular forms of the Step 9 packing lemma. [Ninety159Endpoint.lean](Kakeya/Ninety159Endpoint.lean), [Ninety159ShellPacking.lean](Kakeya/Ninety159ShellPacking.lean)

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
